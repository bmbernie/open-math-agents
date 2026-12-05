import IndependentCore27
import IndependentCoreOverlapBounds

/-! Positive overlaps in a saturated triangle-free graph eliminate a 27-edge core
through 92 edges. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private def slack (b x : ℕ) : ℕ := x*(b+2-x)+2*x+5-5*b
private def five (b : ℕ) : ℕ := if b = 5 then 1 else 0

private theorem weighted_points : ∀ b x : Fin 10, b.val ≤ 5 →
    b.val ≤ x.val+1 → 4 ≤ b.val+x.val → b.val+x.val ≤ 9 →
    let z := slack b x
    (z ≤ 3 → 28*x.val.choose 2+49*b.val ≤ 8*x.val*b.val+1+63*x.val+22*z) ∧
    (z ≤ 6 → 14*x.val.choose 2+29*b.val ≤ 4*x.val*b.val+11+33*x.val+8*z+6*five b) := by
  decide +kernel

private theorem positive_overlap_point : ∀ h k p : Fin 8, 1 ≤ p.val → p ≤ h → p ≤ k →
    p.val*(p.val-1) ≤ 3*(p.val-1)+2*(2*p.val-h.val)+2*(2*p.val-k.val) := by
  decide +kernel

theorem independentCore_27_saturated_through_92 (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27)
    (mUpper : G.edgeFinset.card ≤ 92) : False := by
  classical
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let z (y : V) := slack (b y) (x y)
  let j (y : V) := five (b y)
  let h (a : V) := (coreProfile G T a).card
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let H := ∑ a ∈ S, h a
  let H₂ := ∑ a ∈ S, h a*(h a-1)
  let P := ∑ y ∈ T, (x y).choose 2
  let K := ∑ y ∈ T, x y*b y
  let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
  let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
  let Z := ∑ y ∈ T, z y
  let J := ∑ y ∈ T, j y
  have mLower := independentCore_27_edge_lower G S size tf ind cap bad edges
  have Hdegree : H = ∑ a ∈ S, G.degree a :=
    sum_congr rfl fun a ha => card_coreProfile_compl G S ind ha
  have Hsum : H+27 = G.edgeFinset.card := by
    simpa only [edges, ← Hdegree] using core_edges_and_degrees G S ind
  have xSum : (∑ y ∈ T, x y) = H := by
    rw [Hdegree]
    exact complementary_degree_sum G S ind
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have bSum : (∑ y ∈ T, b y) = 54 := by
    have sum := induced_degree_sum G T
    change (∑ y ∈ T, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at sum
    simpa only [edges] using sum
  have jBound : J ≤ 2 := by
    have bound := core_27_card_five_bound G S tf ind cap bad edges
    rw [card_filter] at bound
    exact bound
  have vertices (y : V) (hy : y ∈ T) : b y ≤ 5 ∧ b y ≤ x y+1 ∧ 4 ≤ b y+x y ∧ b y+x y ≤ 9 := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ 27+x y at sw
    have balance := degreeOn_parts G S y
    change x y+b y = G.degree y at balance
    have := cap y
    have := minimum y
    omega
  have zSum : Z+189 ≤ 3*H := by
    have each (y : V) (hy : y ∈ T) :
        z y+5*b y = x y*coreMixedGain G S y+2*x y+5 := by
      obtain ⟨h₁,h₂,_,h₄⟩ := vertices y hy
      exact Nat.sub_add_cancel
        (clipped27_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₄)
    have sum := sum_congr (s₁ := T) rfl each
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, bSum, xSum] at sum
    change Z+5*54 = (∑ y ∈ T, x y*coreMixedGain G S y)+2*H+14*5 at sum
    have clipped := core_clipped_sum G S tf ind bad
    rw [edges, size, ← Hdegree] at clipped
    change 26*11+(∑ y ∈ T, x y*coreMixedGain G S y) ≤ 11*27+H at clipped
    omega
  have deficits (I : Finset V) (sub : I ⊆ T) :
      (∑ y ∈ I, (4-b y))+(∑ y ∈ I, b y) = I.card*4+∑ y ∈ I, j y := by
    have point (y : V) (hy : y ∈ I) : 4-b y+b y = 4+j y := by
      have bound := (vertices y (sub hy)).1
      by_cases h5 : b y = 5
      · simp [j, five, h5]
      · have b4 : b y ≤ 4 := by omega
        simp [j, five, h5, Nat.sub_add_cancel b4]
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] using
      sum_congr (s₁ := I) rfl point
  have hCap (a : V) : h a ≤ 7 := by
    let I := coreProfile G T a
    have sub : I ⊆ T := filter_subset ..
    have dI := deficits I sub
    have dT := deficits T (by rfl)
    change (∑ y ∈ T, (4-b y))+(∑ y ∈ T, b y) = T.card*4+J at dT
    rw [bSum, sizeT] at dT
    have dLe : (∑ y ∈ I, (4-b y)) ≤ ∑ y ∈ T, (4-b y) := sum_le_sum_of_subset sub
    have loss := core_loss_of_independent_side G sub (coreProfile_independent G tf T a)
    change _+2*(∑ y ∈ I, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at loss
    rw [edges] at loss
    change I.card ≤ 7
    omega
  have bounds := coreOverlap_bounds G S (le_of_eq size) tf ind cap bad
  rw [size] at bounds
  change (∑ ab ∈ S.offDiag, p ab) = 2*P ∧
    11*26+K+C ≤ 11*(G.induce (Sᶜ : Finset V)).edgeFinset.card+2*P ∧
    4*H₂+12*(G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ Q+6*T.offDiag.card at bounds
  rw [edges, offDiag_card, sizeT] at bounds
  obtain ⟨sumP,cut,low⟩ := bounds
  have overlapSize (ab : V × V) : p ab ≤ h ab.1 ∧ p ab ≤ h ab.2 := by
    constructor <;> apply card_le_card <;> intro y hy
    · obtain ⟨hy,h₁,_⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,h₁⟩
    · obtain ⟨hy,_,h₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,h₂⟩
  have positive (ab : V × V) (hab : ab ∈ S.offDiag) : 1 ≤ p ab := by
    obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
    obtain ⟨y,hy₁,hy₂⟩ := saturated ab.1 ab.2 ne (ind ab.1 ha ab.2 hb)
    apply card_pos.mpr
    exact ⟨y, mem_filter.mpr ⟨mem_compl.mpr (fun hy => ind ab.1 ha y hy hy₁),hy₁,hy₂⟩⟩
  have symm (ab : V × V) : p ab.swap = p ab := by
    change (commonRight G.Adj T ab.swap).card = (commonRight G.Adj T ab).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, and_comm]
  have adjC := sum_offDiag_swap S (fun ab => 2*p ab-h ab.2)
  simp only [symm, Prod.snd_swap] at adjC
  have subSum : (∑ ab ∈ S.offDiag, (p ab-1))+110 = 2*P := by
    have sum := sum_congr (s₁ := S.offDiag) rfl fun ab hab => Nat.sub_add_cancel (positive ab hab)
    simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_one, offDiag_card, size,
      sumP] at sum
    exact sum
  have qUpper : Q+330 ≤ 6*P+4*C := by
    have each (ab : V × V) (hab : ab ∈ S.offDiag) :
        p ab*(p ab-1) ≤ 3*(p ab-1)+2*(2*p ab-h ab.1)+2*(2*p ab-h ab.2) := by
      obtain ⟨hp₁,hp₂⟩ := overlapSize ab
      have hc₁ := hCap ab.1
      have hc₂ := hCap ab.2
      exact positive_overlap_point ⟨h ab.1, by omega⟩ ⟨h ab.2, by omega⟩
        ⟨p ab, by omega⟩ (positive ab hab) hp₁ hp₂
    have agg := sum_le_sum each
    simp only [sum_add_distrib, ← mul_sum, adjC] at agg
    change Q ≤ 3*(∑ ab ∈ S.offDiag, (p ab-1))+2*C+2*C at agg
    omega
  have combined : Q+4*K+286 ≤ 14*P := by omega
  have hTangent : 10*H ≤ H₂+330 := by
    have point : ∀ d : Fin 8, 10*d.val ≤ d.val*(d.val-1)+30 := by decide +kernel
    have sum := sum_le_sum (s := S) fun a _ => point ⟨h a, by have := hCap a; omega⟩
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at sum
    exact sum
  by_cases h64 : H ≤ 64
  · have each (y : V) (hy : y ∈ T) :
        28*(x y).choose 2+49*b y ≤ 8*(x y*b y)+1+63*x y+22*z y := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := vertices y hy
      have zz : z y ≤ Z := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hy
      have point := (weighted_points ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄).1
      rw [mul_assoc] at point
      exact point (show z y ≤ 3 by omega)
    have agg := sum_le_sum each
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, bSum, xSum] at agg
    change 28*P+49*54 ≤ 8*K+14*1+63*H+22*Z at agg
    omega
  · have each (y : V) (hy : y ∈ T) :
        14*(x y).choose 2+29*b y ≤ 4*(x y*b y)+11+33*x y+8*z y+6*j y := by
      obtain ⟨h₁,h₂,h₃,h₄⟩ := vertices y hy
      have zz : z y ≤ Z := single_le_sum (f := z) (fun _ _ => Nat.zero_le _) hy
      have point := (weighted_points ⟨b y, by omega⟩ ⟨x y, by omega⟩ h₁ h₂ h₃ h₄).2
      rw [mul_assoc] at point
      exact point (show z y ≤ 6 by omega)
    have agg := sum_le_sum each
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, sizeT, bSum, xSum] at agg
    change 14*P+29*54 ≤ 4*K+14*11+33*H+8*Z+6*J at agg
    omega

end N5Reduction
