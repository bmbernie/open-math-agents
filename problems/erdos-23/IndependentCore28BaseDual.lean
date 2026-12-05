import IndependentCore28Screen
import IndependentCore28Profiles

/-! The count inequalities used by certificates with uncolored overlaps. -/

namespace N5Reduction.Core28Histograms

open Finset
open scoped Classical

structure BaseDual where
  sizes : ℕ → ℤ
  incidences : TypeCode → ℤ
  pairCounts : List ℕ → ℕ → ℤ
  pairMoments : List ℕ → ℤ
  cutWeights : List ℕ → ℕ
  rectangles : ℕ
  average : ℕ

def profileDegree (p : List ℕ) : ℕ := weight Prod.fst coreTypes p
def profileMoment (p : List ℕ) : ℕ := weight (fun t => t.2-1) coreTypes p
def profileSlack (p : List ℕ) : ℤ :=
  2+rowSum (fun t n => (n : ℤ)*((t.2 : ℤ)-t.1-1)) coreTypes p
def profilePenaltyCap (p : List ℕ) : ℕ :=
  let k := profileDegree p
  let h := p.sum
  min k (min (h*(14-h)-k) ((h/2)*(14-h)))

def sizeTerm (d : BaseDual) (hist : List ℕ) : ℤ :=
  rowSum (fun t n => (n : ℤ)*d.sizes t.2) profileTypes hist

def incidenceTerm (d : BaseDual) (profile : List ℕ) : ℤ :=
  rowSum (fun t n => (n : ℤ)*d.incidences t) coreTypes profile

def incidenceBound (d : BaseDual) (hist : List ℕ) : ℤ :=
  rowSum (fun t n => (n*t.2 : ℕ)*d.incidences t) coreTypes hist

def pairCountTerm (d : BaseDual) (hist profile : List ℕ) : ℤ :=
  rowSum (fun t n => (n-(if t.2 = profile.sum then 1 else 0) : ℕ)*
    d.pairCounts profile t.2) profileTypes hist

def profileCoefficient (d : BaseDual) (profiles p : List ℕ) : ℤ :=
  d.sizes p.sum + incidenceTerm d p - pairCountTerm d profiles p -
    d.pairMoments p * profileMoment p - (d.cutWeights p : ℤ)*profileSlack p -
    (d.average : ℤ)*profilePenaltyCap p

def pairDirectional (d : BaseDual) (p q : List ℕ) (intersection : ℕ) : ℤ :=
  d.pairCounts p q.sum + d.pairMoments p * intersection +
    (d.cutWeights p : ℤ)*(2*intersection-q.sum : ℕ)

def pairCoefficient (d : BaseDual) (p q : List ℕ) (intersection : ℕ) : ℤ :=
  pairDirectional d p q intersection+pairDirectional d q p intersection -
    (d.rectangles : ℤ)*intersection.choose 2

def dualBound (d : BaseDual) (core profiles : List ℕ) : ℤ :=
  let h₂ := weight (fun t => t.2*(t.2-1)) profileTypes profiles
  let D := weight (fun t => t.1*t.1) coreTypes core
  sizeTerm d profiles + incidenceBound d core -
    (d.rectangles : ℤ)*((h₂ : ℤ)-189) - (d.average : ℤ)*((D : ℤ)-28)

theorem offDiag_sum_swap_int {α : Type*} (U : Finset α) (f : α × α → ℤ) :
    (∑ p ∈ U.offDiag, f p.swap) = ∑ p ∈ U.offDiag, f p := by
  have closed {p : α × α} (hp : p ∈ U.offDiag) : p.swap ∈ U.offDiag := by
    obtain ⟨h₁,h₂,h₃⟩ := mem_offDiag.mp hp
    exact mem_offDiag.mpr ⟨h₂,h₁,h₃.symm⟩
  exact sum_bij (fun p _ => p.swap) (fun _ hp => closed hp)
    (fun p _ q _ equal => by simpa only [Prod.swap_swap] using congrArg Prod.swap equal)
    (fun p hp => ⟨p.swap,closed hp,Prod.swap_swap p⟩) (fun _ _ => rfl)

theorem offDiag_sum_erase_int {α : Type*} [DecidableEq α] (U : Finset α) (f : α × α → ℤ) :
    (∑ p ∈ U.offDiag, f p) = ∑ x ∈ U, ∑ y ∈ U.erase x, f (x,y) := by
  have pairs : U.offDiag = (U ×ˢ U).filter (fun p => p.1 ≠ p.2) := by
    ext p
    simp only [mem_offDiag, mem_filter, mem_product, and_assoc]
  rw [pairs,sum_filter,sum_product]
  apply sum_congr rfl
  intro x _
  have inner : U.erase x = U.filter (fun y => x ≠ y) := by
    ext y
    simp [ne_comm,and_comm]
  rw [inner,sum_filter]

theorem BaseDual.model_upper {α : Type*} [DecidableEq α] (d : BaseDual)
    (S : Finset α) (core profiles : List ℕ)
    (tag : α → List ℕ) (p : α × α → ℕ) (symmetric : ∀ ab, p ab.swap = p ab)
    (sizeSum : (∑ a ∈ S, d.sizes (tag a).sum) = sizeTerm d profiles)
    (incidenceSum : (∑ a ∈ S, incidenceTerm d (tag a)) = incidenceBound d core)
    (pairCount : ∀ a ∈ S, (∑ b ∈ S.erase a, d.pairCounts (tag a) (tag b).sum) =
      pairCountTerm d profiles (tag a))
    (momentSum : ∀ a ∈ S, (∑ b ∈ S.erase a, p (a,b)) = profileMoment (tag a))
    (cutSum : ∀ a ∈ S, (((∑ b ∈ S.erase a, (2*p (a,b)-(tag b).sum)) : ℕ) : ℤ) ≤ profileSlack (tag a))
    (rect : 2*((weight (fun t => t.2*(t.2-1)) profileTypes profiles : ℤ)-189) ≤
      ((∑ ab ∈ S.offDiag, (p ab).choose 2) : ℤ))
    (avg : ((weight (fun t => t.1*t.1) coreTypes core : ℕ) : ℤ)-28 ≤
      ((∑ a ∈ S, profilePenaltyCap (tag a)) : ℤ)) :
    2*(∑ a ∈ S, profileCoefficient d profiles (tag a))+
      (∑ ab ∈ S.offDiag, pairCoefficient d (tag ab.1) (tag ab.2) (p ab)) ≤
      2*dualBound d core profiles := by
  let endpoint (ab : α × α) := pairDirectional d (tag ab.1) (tag ab.2) (p ab)
  let N (a : α) := pairCountTerm d profiles (tag a)+
    d.pairMoments (tag a)*profileMoment (tag a)+(d.cutWeights (tag a) : ℤ)*profileSlack (tag a)
  have pairUpper (a : α) (ha : a ∈ S) : (∑ b ∈ S.erase a, endpoint (a,b)) ≤ N a := by
    have cBound := mul_le_mul_of_nonneg_left (cutSum a ha) (Int.natCast_nonneg (d.cutWeights (tag a)))
    simp only [endpoint, pairDirectional, sum_add_distrib, ← mul_sum, ← Nat.cast_sum,
      pairCount a ha, momentSum a ha, N]
    omega
  have sumEnd : (∑ ab ∈ S.offDiag, endpoint ab) ≤ ∑ a ∈ S, N a := by
    rw [offDiag_sum_erase_int]
    exact sum_le_sum pairUpper
  have both :=
    offDiag_sum_swap_int S endpoint
  have pairTotal :
      (∑ ab ∈ S.offDiag, pairCoefficient d (tag ab.1) (tag ab.2) (p ab)) =
        2*(∑ ab ∈ S.offDiag, endpoint ab) -
          (d.rectangles : ℤ)*((∑ ab ∈ S.offDiag, (p ab).choose 2) : ℤ) := by
    have term (ab : α × α) : pairCoefficient d (tag ab.1) (tag ab.2) (p ab) =
        endpoint ab+endpoint ab.swap-(d.rectangles : ℤ)*(p ab).choose 2 := by
      simp only [pairCoefficient, endpoint, Prod.fst_swap, Prod.snd_swap, symmetric]
    simp only [term, sum_sub_distrib, sum_add_distrib, both, ← mul_sum, ← Nat.cast_sum]
    ring
  have profileTotal :
      (∑ a ∈ S, profileCoefficient d profiles (tag a)) =
        sizeTerm d profiles+incidenceBound d core-(∑ a ∈ S, N a) -
          (d.average : ℤ)*((∑ a ∈ S, profilePenaltyCap (tag a)) : ℤ) := by
    simp only [profileCoefficient, sum_sub_distrib, sum_add_distrib, sizeSum,
      incidenceSum, N, ← mul_sum, ← Nat.cast_sum]
    ring
  have rectBound := mul_le_mul_of_nonneg_left rect (Int.natCast_nonneg d.rectangles)
  have avgBound := mul_le_mul_of_nonneg_left avg (Int.natCast_nonneg d.average)
  rw [profileTotal, pairTotal]
  unfold dualBound
  dsimp only
  linarith only [sumEnd, rectBound, avgBound]

theorem BaseDual.eliminates_model {α : Type*} [DecidableEq α] (d : BaseDual)
    (S : Finset α) (size : S.card = 11) (core profiles : List ℕ)
    (tag : α → List ℕ) (p : α × α → ℕ) (symmetric : ∀ ab, p ab.swap = p ab)
    (sizeSum : (∑ a ∈ S, d.sizes (tag a).sum) = sizeTerm d profiles)
    (incidenceSum : (∑ a ∈ S, incidenceTerm d (tag a)) = incidenceBound d core)
    (pairCount : ∀ a ∈ S, (∑ b ∈ S.erase a, d.pairCounts (tag a) (tag b).sum) =
      pairCountTerm d profiles (tag a))
    (momentSum : ∀ a ∈ S, (∑ b ∈ S.erase a, p (a,b)) = profileMoment (tag a))
    (cutSum : ∀ a ∈ S, (((∑ b ∈ S.erase a, (2*p (a,b)-(tag b).sum)) : ℕ) : ℤ) ≤ profileSlack (tag a))
    (rect : 2*((weight (fun t => t.2*(t.2-1)) profileTypes profiles : ℤ)-189) ≤
      ((∑ ab ∈ S.offDiag, (p ab).choose 2) : ℤ))
    (avg : ((weight (fun t => t.1*t.1) coreTypes core : ℕ) : ℤ)-28 ≤
      ((∑ a ∈ S, profilePenaltyCap (tag a)) : ℤ))
    (offset : ℤ)
    (profileSign : ∀ a ∈ S, 0 ≤ profileCoefficient d profiles (tag a)+offset)
    (pairSign : ∀ ab ∈ S.offDiag, 0 ≤ pairCoefficient d (tag ab.1) (tag ab.2) (p ab)+offset)
    (negative : dualBound d core profiles+66*offset < 0) : False := by
  have upper := d.model_upper S core profiles tag p symmetric sizeSum incidenceSum pairCount
    momentSum cutSum rect avg
  have profilesLower := sum_le_sum (s := S) profileSign
  have pairsLower := sum_le_sum (s := S.offDiag) pairSign
  simp only [sum_const_zero, sum_add_distrib, sum_const, nsmul_eq_mul, size, offDiag_card]
    at profilesLower pairsLower
  norm_num at profilesLower pairsLower
  omega

end N5Reduction.Core28Histograms
