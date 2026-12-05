import IndependentCore28Types

/-! Four weighted overlap inequalities for the twenty-eight-edge branch. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

def e28SlopeQ : Fin 4 → ℕ := ![17,8,1,7]
def e28SlopeR : Fin 4 → ℕ := ![18,12,1,8]
def e28SlopeS : Fin 4 → ℕ := ![15,5,1,5]

def e28PairBound (i : Fin 4) (h k : ℕ) : ℤ :=
  let bounds : Array (Array (Array ℤ)) := #[
    #[#[-18, -18, -18, -18, -18],
      #[-18, -18, -18, -18, -15],
      #[-18, -18, -3, -3, 0],
      #[-18, -18, -3, 21, 15],
      #[-18, -15, 0, 15, 92]],
    #[#[-12, -12, -12, -12, -12],
      #[-12, -12, -12, -12, -12],
      #[-12, -12, -12, -12, -10],
      #[-12, -12, -12, 14, 3],
      #[-12, -12, -10, 3, 48]],
    #[#[-1, -1, -1, -1, -1],
      #[-1, -1, -1, -1, -1],
      #[-1, -1, 0, 0, 0],
      #[-1, -1, 0, 0, 1],
      #[-1, -1, 0, 1, 4]],
    #[#[-8, -8, -8, -8, -8],
      #[-8, -8, -8, -8, -5],
      #[-8, -8, -3, -3, 0],
      #[-8, -8, -3, 21, 12],
      #[-8, -5, 0, 12, 52]]]
  ((bounds[i.val]!)[h-4]!)[k-4]!

theorem e28_pair_bound_point : ∀ (i : Fin 4) (h k p : Fin 9),
    4 ≤ h.val → 4 ≤ k.val → 1 ≤ p.val → p ≤ h → p ≤ k →
    (p < h ∧ p < k ∨ h = k) →
    (e28SlopeQ i : ℤ)*(p.val*(p.val-1) : ℕ) ≤
      2*(e28SlopeR i : ℤ)*p.val +
      2*(e28SlopeS i : ℤ)*((2*p.val-h.val)+(2*p.val-k.val) : ℕ) +
      2*e28PairBound i h k := by decide +kernel

theorem e28_pair_bound_symm : ∀ (i : Fin 4) (h k : Fin 9),
    4 ≤ h.val → 4 ≤ k.val → e28PairBound i h k = e28PairBound i k h := by decide +kernel

theorem core_28_overlap_slope (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) (i : Fin 4) :
    let T := Sᶜ
    let h (a : V) := (coreProfile G T a).card
    let H₂ := ∑ a ∈ S, h a*(h a-1)
    let P := ∑ y ∈ T, (degreeOn G S y).choose 2
    let K := ∑ y ∈ T, degreeOn G S y*degreeOn G T y
    0 ≤ (∑ ab ∈ S.offDiag, e28PairBound i (h ab.1) (h ab.2)) +
      2*(e28SlopeR i : ℤ)*P + 2*(e28SlopeS i : ℤ)*(22+2*P-K) -
        2*(e28SlopeQ i : ℤ)*(H₂-189) := by
  classical
  let T := Sᶜ
  let h (a : V) := (coreProfile G T a).card
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let H₂ := ∑ a ∈ S, h a*(h a-1)
  let P := ∑ y ∈ T, (degreeOn G S y).choose 2
  let K := ∑ y ∈ T, degreeOn G S y*degreeOn G T y
  let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
  let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
  let q : ℤ := e28SlopeQ i
  let r : ℤ := e28SlopeR i
  let s : ℤ := e28SlopeS i
  let W := ∑ ab ∈ S.offDiag, e28PairBound i (h ab.1) (h ab.2)
  have hCaps (a : V) (ha : a ∈ S) : 4 ≤ h a ∧ h a ≤ 8 :=
    (core_28_type_parameters G S size tf ind cap minimum bad saturated edges).2.2.2.2.2 a ha
  have bounds := coreOverlap_bounds G S (le_of_eq size) tf ind cap bad
  rw [size] at bounds
  change (∑ ab ∈ S.offDiag, p ab) = 2*P ∧
    11*26+K+C ≤ 11*(G.induce (Sᶜ : Finset V)).edgeFinset.card+2*P ∧
    4*H₂+12*(G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ Q+6*T.offDiag.card at bounds
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  rw [edges, offDiag_card, sizeT] at bounds
  obtain ⟨sumP,cn,low⟩ := bounds
  have anyPair (ab : V × V) (hab : ab ∈ S.offDiag) :
      1 ≤ p ab ∧ p ab ≤ h ab.1 ∧ p ab ≤ h ab.2 ∧
        (p ab < h ab.1 ∧ p ab < h ab.2 ∨ h ab.1 = h ab.2) := by
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    obtain ⟨y,hy₁,hy₂⟩ := saturated ab.1 ab.2 ne (ind ab.1 ha ab.2 hb)
    have inside : y ∈ T := mem_compl.mpr fun hy => ind ab.1 ha y hy hy₁
    have pos : 1 ≤ p ab := card_pos.mpr ⟨y,mem_filter.mpr ⟨inside,hy₁,hy₂⟩⟩
    have sa : commonRight G.Adj T ab ⊆ coreProfile G T ab.1 := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.1⟩
    have sb : commonRight G.Adj T ab ⊆ coreProfile G T ab.2 := fun y hy =>
      mem_filter.mpr ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2.2⟩
    have ca : p ab ≤ h ab.1 := card_le_card sa
    have cb : p ab ≤ h ab.2 := card_le_card sb
    refine ⟨pos,ca,cb, ?_⟩
    by_cases he : h ab.1 = h ab.2
    · exact Or.inr he
    · apply Or.inl
      constructor
      · by_contra! nlt
        have same := eq_of_subset_of_card_le sa nlt
        have sub : coreProfile G T ab.1 ⊆ coreProfile G T ab.2 := by rw [← same]; exact sb
        have profiles := saturated_profile_eq_of_subset G S tf ind saturated ha sub
        exact he (congrArg Finset.card profiles)
      · by_contra! nlt
        have same := eq_of_subset_of_card_le sb nlt
        have sub : coreProfile G T ab.2 ⊆ coreProfile G T ab.1 := by rw [← same]; exact sa
        have profiles := saturated_profile_eq_of_subset G S tf ind saturated hb sub
        exact he (congrArg Finset.card profiles).symm
  have pairSym (ab : V × V) : p ab.swap = p ab := by
    change (commonRight G.Adj T ab.swap).card = (commonRight G.Adj T ab).card
    apply congrArg Finset.card
    ext y
    simp [commonRight,and_comm]
  have adjC := sum_offDiag_swap S (fun ab => 2*p ab-h ab.2)
  simp only [pairSym, Prod.snd_swap] at adjC
  have pair (ab : V × V) (hab : ab ∈ S.offDiag) :
      q*(p ab*(p ab-1) : ℕ) ≤ 2*r*p ab +
        2*s*((2*p ab-h ab.1)+(2*p ab-h ab.2) : ℕ) + 2*e28PairBound i (h ab.1) (h ab.2) := by
    obtain ⟨ha,hb,_⟩ := mem_offDiag.mp hab
    obtain ⟨h₁,h₂⟩ := hCaps ab.1 ha
    obtain ⟨h₃,h₄⟩ := hCaps ab.2 hb
    obtain ⟨pp,pa,pb,cases⟩ := anyPair ab hab
    apply e28_pair_bound_point i ⟨h ab.1, by omega⟩ ⟨h ab.2, by omega⟩ ⟨p ab, by omega⟩ h₁ h₃ pp pa pb
    rcases cases with lt | equal
    · exact Or.inl lt
    · exact Or.inr (Fin.ext equal)
  have agg := sum_le_sum pair
  simp only [Nat.cast_add, sum_add_distrib, ← mul_sum, ← Nat.cast_sum, sumP, adjC] at agg
  change q*Q ≤ 2*r*((2*P : ℕ) : ℤ)+2*s*((C : ℤ)+(C : ℤ))+2*W at agg
  have cq : (4 : ℤ)*H₂ ≤ Q+756 := by exact_mod_cast (show 4*H₂ ≤ Q+756 by omega)
  have cc : (C : ℤ)+K ≤ 22+2*P := by exact_mod_cast (show C+K ≤ 22+2*P by omega)
  have qNonneg : 0 ≤ q := Int.natCast_nonneg _
  have sNonneg : 0 ≤ (4 : ℤ)*s := mul_nonneg (by decide) (Int.natCast_nonneg _)
  have lower := mul_le_mul_of_nonneg_left cq qNonneg
  have upper := mul_le_mul_of_nonneg_left cc sNonneg
  change 0 ≤ W+2*r*P+2*s*(22+2*P-K)-2*q*(H₂-189)
  push_cast at agg
  nlinarith

end N5Reduction
