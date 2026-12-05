import IndependentCore28Domain

/-! Check count certificates whose pair scores use the total overlap. -/

namespace N5Reduction.Core28Histograms

open Finset SimpleGraph
open scoped Classical

structure BaseWitness (core profiles : List ℕ) where
  dual : BaseDual
  offset : ℤ
  profileSign : ∀ q ∈ possibleProfiles core profiles, 0 ≤ profileCoefficient dual profiles q+offset
  pairSign : ∀ q ∈ possibleProfiles core profiles, ∀ r ∈ possibleProfiles core profiles,
    ∀ p, allowsPair core q r p = true → 0 ≤ pairCoefficient dual q r p+offset
  negative : dualBound dual core profiles+66*offset < 0

structure WitnessCase where
  core : List ℕ
  profiles : List ℕ
  witness : BaseWitness core profiles

def WitnessCase.key (w : WitnessCase) : Case := (w.core,w.profiles)

theorem witness_of_mem_key (cases : List WitnessCase) {core profiles : List ℕ}
    (hm : (core,profiles) ∈ cases.map WitnessCase.key) : Nonempty (BaseWitness core profiles) := by
  obtain ⟨w,_,eq⟩ := List.mem_map.mp hm
  change (w.core,w.profiles) = (core,profiles) at eq
  obtain ⟨hb,ha⟩ := Prod.mk.inj eq
  rw [← hb,← ha]
  exact ⟨w.witness⟩

def checkProfileSigns (core profiles : List ℕ) (d : BaseDual) (offset : ℤ) : Bool :=
  (possibleProfiles core profiles).all (fun q => decide (0 ≤ profileCoefficient d profiles q+offset))

def checkPairSigns (core profiles : List ℕ) (d : BaseDual) (offset : ℤ) : Bool :=
  let qs := possibleProfiles core profiles
  qs.all fun q => qs.all fun r => (List.range 9).all fun p =>
    !allowsPair core q r p || decide (0 ≤ pairCoefficient d q r p+offset)

private theorem member_bounds {core profiles q : List ℕ} (hm : q ∈ possibleProfiles core profiles) :
    4 ≤ q.sum ∧ q.sum ≤ 8 ∧ 0 < profileSizeCount profiles q.sum := by
  have ok := (List.mem_filter.mp hm).2
  simp only [allowsProfile,decide_eq_true_eq] at ok
  exact ⟨ok.1,ok.2.1,ok.2.2.1⟩

theorem possibleProfile_member_bounds {core profiles q : List ℕ} (hm : q ∈ possibleProfiles core profiles) :
    4 ≤ q.sum ∧ q.sum ≤ 8 ∧ 0 < profileSizeCount profiles q.sum :=
  member_bounds hm

def checkedBaseWitness (core profiles : List ℕ) (d : BaseDual) (offset : ℤ)
    (h : checkProfileSigns core profiles d offset = true)
    (p : checkPairSigns core profiles d offset = true)
    (n : dualBound d core profiles+66*offset < 0) : BaseWitness core profiles := by
  refine ⟨d,offset,?_,?_,n⟩
  · intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  · intro q hq r hr k hk
    have hi := (member_bounds hq).2.1
    have restrictions := hk
    simp only [allowsPair,decide_eq_true_eq] at restrictions
    have le : k ≤ q.sum := restrictions.2.2.1.trans (min_le_left ..)
    have kr : k ∈ List.range 9 := List.mem_range.mpr (by omega)
    have values := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp p q hq) r hr) k kr
    simpa [hk] using values

structure SizeDual where
  sizes : ℕ → ℤ
  incidences : TypeCode → ℤ
  pairCounts : ℕ → ℕ → ℤ
  pairMoments : ℕ → ℤ
  cutWeights : ℕ → ℕ
  rectangles : ℕ
  average : ℕ

def SizeDual.toBase (d : SizeDual) : BaseDual :=
  ⟨d.sizes,d.incidences,(fun q => d.pairCounts q.sum),(fun q => d.pairMoments q.sum),
    (fun q => d.cutWeights q.sum),d.rectangles,d.average⟩

def SizeDual.pairScore (d : SizeDual) (h k p : ℕ) : ℤ :=
  d.pairCounts h k + d.pairMoments h*p + (d.cutWeights h : ℤ)*(2*p-k : ℕ) +
    (d.pairCounts k h+d.pairMoments k*p+(d.cutWeights k : ℤ)*(2*p-h : ℕ)) -
      (d.rectangles : ℤ)*p.choose 2

def sizePair (profiles : List ℕ) (h k p : ℕ) : Bool :=
  decide (4 ≤ h ∧ 4 ≤ k ∧ 0 < profileSizeCount profiles h ∧ 0 < profileSizeCount profiles k ∧
    1 ≤ p ∧ p ≤ min h k ∧ (p < min h k ∨ h = k))

def checkSizePairSigns (profiles : List ℕ) (d : SizeDual) (offset : ℤ) : Bool :=
  (List.range 9).all fun h => (List.range 9).all fun k => (List.range 9).all fun p =>
    !sizePair profiles h k p || decide (0 ≤ d.pairScore h k p+offset)

def checkedSizeWitness (core profiles : List ℕ) (d : SizeDual) (offset : ℤ)
    (h : checkProfileSigns core profiles d.toBase offset = true)
    (p : checkSizePairSigns profiles d offset = true)
    (n : dualBound d.toBase core profiles+66*offset < 0) : BaseWitness core profiles := by
  refine ⟨d.toBase,offset,?_,?_,n⟩
  · intro q hq
    exact of_decide_eq_true (List.all_eq_true.mp h q hq)
  · intro q hq r hr k hk
    obtain ⟨qLo,qHi,qPos⟩ := member_bounds hq
    obtain ⟨rLo,rHi,rPos⟩ := member_bounds hr
    have restrictions := hk
    simp only [allowsPair,decide_eq_true_eq] at restrictions
    have kLo : 1 ≤ k := (le_max_left 1 _).trans restrictions.1
    have kr : k ∈ List.range 9 :=
      List.mem_range.mpr (lt_of_le_of_lt restrictions.2.2.1 (lt_of_le_of_lt (min_le_left ..) (by omega)))
    have qr : q.sum ∈ List.range 9 := List.mem_range.mpr (by omega)
    have rr : r.sum ∈ List.range 9 := List.mem_range.mpr (by omega)
    have fit : sizePair profiles q.sum r.sum k = true := by
      exact decide_eq_true ⟨qLo,rLo,qPos,rPos,kLo,restrictions.2.2.1,restrictions.2.2.2⟩
    have values := List.all_eq_true.mp
      (List.all_eq_true.mp (List.all_eq_true.mp p q.sum qr) r.sum rr) k kr
    have bound : 0 ≤ d.pairScore q.sum r.sum k+offset := by simpa [fit] using values
    simpa only [SizeDual.pairScore, pairCoefficient, pairDirectional, SizeDual.toBase] using bound

theorem BaseWitness.eliminates (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    let T := Sᶜ
    let c (y : V) := (degreeOn G T y,degreeOn G S y)
    let h (a : V) := (0,(coreProfile G T a).card)
    BaseWitness (histogram coreTypes T c) (histogram profileTypes S h) → False := by
  let T := Sᶜ
  let c (y : V) := (degreeOn G T y,degreeOn G S y)
  let h (a : V) := (0,(coreProfile G T a).card)
  let B := histogram coreTypes T c
  let A := histogram profileTypes S h
  let q (a : V) := histogram coreTypes (coreProfile G T a) c
  change BaseWitness B A → False
  intro cert
  apply BaseDual.eliminates_graph G S size tf ind cap minimum bad saturated edges cert.dual cert.offset
  · intro a ha
    exact cert.profileSign (q a) (actual_mem_possibleProfiles G S size tf ind cap minimum bad saturated edges ha)
  · intro ab hab
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    exact cert.pairSign (q ab.1)
      (actual_mem_possibleProfiles G S size tf ind cap minimum bad saturated edges ha)
      (q ab.2) (actual_mem_possibleProfiles G S size tf ind cap minimum bad saturated edges hb)
      (commonRight G.Adj T ab).card
      (actual_allowsPair G S size tf ind cap minimum bad saturated edges hab)
  · exact cert.negative

end N5Reduction.Core28Histograms
