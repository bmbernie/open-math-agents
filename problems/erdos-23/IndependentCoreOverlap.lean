import IndependentCoreClipped
import IndependentCoreRectangles

/-! An independent side of size eleven cannot have a complementary core with 26 edges
when the entire graph has at most 92 edges and maximum degree nine. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem rectangle_lower_point : ∀ d : Fin 12, 4*d.val ≤ d.val*(d.val-1)+6 := by
  decide +kernel

private theorem rectangle_upper_point : ∀ h k p : Fin 8, p ≤ h → p ≤ k →
    p.val*(p.val-1) ≤ 2*p.val+2*(2*p.val-h.val)+2*(2*p.val-k.val) := by
  decide +kernel

private theorem rectangle_upper_regular : ∀ p : Fin 7,
    p.val*(p.val-1) ≤ 2*p.val+3*(2*p.val-6) := by
  decide +kernel

private theorem degree_tangents : ∀ h : Fin 8,
    10*h.val ≤ h.val*(h.val-1)+30 ∧
    11*h.val+(if h.val = 6 then 0 else 1) ≤ h.val*(h.val-1)+36 := by
  decide +kernel

private theorem incidence_moment_point : ∀ b x : Fin 10, b ≤ x →
    x.val*(x.val-1) = 2*x.val.choose 2 ∧
    x.val*(x.val-1)+x.val = x.val*b.val+x.val*(x.val-b.val) := by
  decide +kernel

theorem rectangle_lower (G : SimpleGraph V) (S T : Finset V)
    (hs : S.card ≤ 11) (tf : G.CliqueFree 3) :
    let U := T.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)
    let t (p : V × V) := (commonLeft G.Adj S p).card
    (4 * ∑ p ∈ T.offDiag, t p) ≤
      (∑ p ∈ T.offDiag, t p*(t p-1)) + 6*U.card := by
  classical
  let U := T.offDiag.filter (fun p => ¬ G.Adj p.1 p.2)
  let t (p : V × V) := (commonLeft G.Adj S p).card
  have vanishes {p : V × V} (hadj : G.Adj p.1 p.2) : t p = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    obtain ⟨_, h₁, h₂⟩ := mem_filter.mp ha
    exact tf {a,p.1,p.2} (is3Clique_triple_iff.mpr ⟨h₁,h₂,hadj⟩)
  have s₁ : (∑ p ∈ U, t p) = ∑ p ∈ T.offDiag, t p := by
    apply sum_subset (filter_subset ..)
    intro p hp hnot
    exact vanishes (by simpa [U, hp] using hnot)
  have s₂ : (∑ p ∈ U, t p*(t p-1)) = ∑ p ∈ T.offDiag, t p*(t p-1) := by
    apply sum_subset (filter_subset ..)
    intro p hp hnot
    rw [vanishes (by simpa [U, hp] using hnot), zero_mul]
  have each (p : V × V) : 4*t p ≤ t p*(t p-1)+6 := by
    have bound : t p ≤ 11 := (card_le_card (filter_subset ..)).trans hs
    exact rectangle_lower_point ⟨t p, by omega⟩
  have sum := sum_le_sum (s := U) fun p _ => each p
  simp only [← mul_sum, sum_add_distrib, s₁, s₂, sum_const, nsmul_eq_mul, Nat.cast_id] at sum
  simpa only [mul_comm U.card] using sum

theorem independentCore_26_impossible_through_92 (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 26)
    (mUpper : G.edgeFinset.card ≤ 92) : False := by
  classical
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let h (a : V) := (coreProfile G T a).card
  let p (ab : V × V) := (commonRight G.Adj T ab).card
  let H := ∑ a ∈ S, h a
  let H₂ := ∑ a ∈ S, h a*(h a-1)
  let P := ∑ y ∈ T, (x y).choose 2
  let E := ∑ y ∈ T, x y*(x y-b y)
  let Q := ∑ ab ∈ S.offDiag, p ab*(p ab-1)
  let C := ∑ ab ∈ S.offDiag, (2*p ab-h ab.2)
  let K := ∑ y ∈ T, x y*b y
  have mLower := independentCore_26_edge_lower G S tf ind cap bad edges
  have mCases : G.edgeFinset.card = 91 ∨ G.edgeFinset.card = 92 := by omega
  have moments := independentCore_26_cross_moments G S size tf ind cap minimum bad edges mCases
  change (G.edgeFinset.card = 91 → P ≤ 124 ∧ E ≤ 65) ∧
    (G.edgeFinset.card = 92 → P ≤ 129 ∧ E ≤ 73) at moments
  have hDegree : H = ∑ a ∈ S, G.degree a :=
    sum_congr rfl fun a ha => card_coreProfile_compl G S ind ha
  have Hsum : H + 26 = G.edgeFinset.card := by
    simpa only [← hDegree, edges] using core_edges_and_degrees G S ind
  have xSum : (∑ y ∈ T, x y) = H := by
    rw [hDegree]
    exact complementary_degree_sum G S ind
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have bSum : (∑ y ∈ T, b y) = 52 := by
    have sum := induced_degree_sum G T
    change (∑ y ∈ T, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at sum
    simpa only [edges] using sum
  have pointBounds (y : V) (hy : y ∈ T) : b y ≤ 4 ∧ b y ≤ x y ∧ x y ≤ 9 := by
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ 26+x y at sw
    have balance := degreeOn_parts G S y
    change x y+b y = G.degree y at balance
    have := cap y
    omega
  have deficit (U : Finset V) (sub : U ⊆ T) :
      (∑ y ∈ U, (4-b y)) + (∑ y ∈ U, b y) = 4*U.card := by
    have each (y : V) (hy : y ∈ U) : (4-b y)+b y = 4 :=
      Nat.sub_add_cancel (pointBounds y (sub hy)).1
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, mul_comm U.card] using
      sum_congr (s₁ := U) rfl each
  have hCap (a : V) : h a ≤ 7 := by
    let I := coreProfile G T a
    have sub : I ⊆ T := filter_subset ..
    have dI := deficit I sub
    have dT := deficit T (by rfl)
    rw [bSum, sizeT] at dT
    have dLe : (∑ y ∈ I, (4-b y)) ≤ ∑ y ∈ T, (4-b y) := sum_le_sum_of_subset sub
    have loss := core_loss_of_independent_side G sub (coreProfile_independent G tf T a)
    change _ + 2 * (∑ y ∈ I, b y) = 2 * (G.induce (Sᶜ : Finset V)).edgeFinset.card at loss
    rw [edges] at loss
    change I.card ≤ 7
    omega
  have overlapSize (ab : V × V) : p ab ≤ h ab.1 ∧ p ab ≤ h ab.2 := by
    constructor <;> apply card_le_card <;> intro y hy
    · obtain ⟨hy, h₁, _⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,h₁⟩
    · obtain ⟨hy, _, h₂⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨hy,h₂⟩
  have moment (y : V) (hy : y ∈ T) :
      x y*(x y-1) = 2*(x y).choose 2 ∧
      x y*(x y-1)+x y = x y*b y+x y*(x y-b y) := by
    obtain ⟨hb,hbx,hx⟩ := pointBounds y hy
    exact incidence_moment_point ⟨b y, by omega⟩ ⟨x y, by omega⟩ hbx
  have sumP : (∑ ab ∈ S.offDiag, p ab) = 2*P := by
    calc
      _ = ∑ y ∈ T, ((S.filter fun a => G.Adj a y).offDiag).card :=
        sum_commonRight G.Adj S T
      _ = ∑ y ∈ T, 2*(x y).choose 2 := by
        apply sum_congr rfl
        intro y hy
        have neighbors : (S.filter fun a => G.Adj a y) = coreProfile G S y := by
          ext a
          simp [coreProfile, G.adj_comm a y]
        rw [card_offDiag_mul, neighbors, coreProfile_card_eq_degreeOn]
        exact (moment y hy).1
      _ = _ := (mul_sum _ _ _).symm
  have sumK := sum_congr (s₁ := T) rfl
    (fun y hy => (moment y hy).1 ▸ (moment y hy).2)
  simp only [sum_add_distrib, ← mul_sum, xSum] at sumK
  have relation : 2*P+H = K+E := sumK
  have cuts := sum_le_sum (s := S) (fun a ha => coreProfile_cut_overlap G S tf ind bad ha)
  change (∑ a ∈ S, (26+(∑ y ∈ coreProfile G T a, b y)+
    (∑ b ∈ S.erase a, (2*p (a,b)-h b)))) ≤
    ∑ a ∈ S, ((G.induce (Sᶜ : Finset V)).edgeFinset.card + (∑ b ∈ S.erase a, p (a,b))) at cuts
  simp only [sum_add_distrib, profile_weight_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size, edges] at cuts
  have sumC := sum_offDiag_eq_erase S (fun ab => 2*p ab-h ab.2)
  change C = ∑ a ∈ S, ∑ b ∈ S.erase a, (2*p (a,b)-h b) at sumC
  have sumPOff := sum_offDiag_eq_erase S p
  rw [← sumC, ← sumPOff, sumP] at cuts
  change 11*26+K+C ≤ 11*26+2*P at cuts
  have correction : C+H ≤ E := by omega
  let t (yz : V × V) := (commonLeft G.Adj S yz).card
  let U := T.offDiag.filter (fun yz => ¬ G.Adj yz.1 yz.2)
  have nonadj := card_core_nonadj G T
  change U.card + 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card = T.offDiag.card at nonadj
  rw [edges, offDiag_card, sizeT] at nonadj
  have lower := rectangle_lower G S T (le_of_eq size) tf
  change 4*(∑ yz ∈ T.offDiag, t yz) ≤ (∑ yz ∈ T.offDiag, t yz*(t yz-1)) + 6*U.card at lower
  have sumH₂ : (∑ yz ∈ T.offDiag, t yz) = H₂ := by
    rw [sum_commonLeft G.Adj S T]
    exact sum_congr rfl fun a _ => card_offDiag_mul (coreProfile G T a)
  have rectangles := sum_ordered_rectangles G.Adj S T
  simp only [card_offDiag_mul] at rectangles
  change Q = ∑ yz ∈ T.offDiag, t yz*(t yz-1) at rectangles
  have rectLower : 4*H₂ ≤ Q+780 := by omega
  have symmetry (ab : V × V) : p ab.swap = p ab := by
    change (commonRight G.Adj T ab.swap).card = (commonRight G.Adj T ab).card
    apply congrArg Finset.card
    ext y
    simp [commonRight, and_comm]
  have adjC := sum_offDiag_swap S (fun ab => 2*p ab-h ab.2)
  simp only [symmetry, Prod.snd_swap] at adjC
  have rectUpper : Q ≤ 4*P+4*C := by
    have each (ab : V × V) :
        p ab*(p ab-1) ≤ 2*p ab+2*(2*p ab-h ab.1)+2*(2*p ab-h ab.2) := by
      obtain ⟨hp₁,hp₂⟩ := overlapSize ab
      exact rectangle_upper_point ⟨h ab.1, by have := hCap ab.1; omega⟩
        ⟨h ab.2, by have := hCap ab.2; omega⟩
        ⟨p ab, by have := hCap ab.1; omega⟩ hp₁ hp₂
    have s := sum_le_sum (s := S.offDiag) fun ab _ => each ab
    simp only [sum_add_distrib, ← mul_sum, sumP, adjC] at s
    change Q ≤ 2*(2*P)+2*C+2*C at s
    omega
  have tangent (a : V) :
      10*h a ≤ h a*(h a-1)+30 ∧
      11*h a+(if h a = 6 then 0 else 1) ≤ h a*(h a-1)+36 :=
    degree_tangents ⟨h a, by have := hCap a; omega⟩
  rcases mCases with m91 | m92
  · obtain ⟨pBound,eBound⟩ := moments.1 m91
    have s := sum_le_sum (s := S) fun a _ => (tangent a).1
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at s
    change 10*H ≤ H₂+11*30 at s
    omega
  · obtain ⟨pBound,eBound⟩ := moments.2 m92
    by_cases hReg : ∀ a ∈ S, h a = 6
    · have hRegSum : H₂ = 330 := by
        calc
          H₂ = ∑ _a ∈ S, (30 : ℕ) := sum_congr rfl fun a ha => by rw [hReg a ha]
          _ = 330 := by simp [size]
      have each (ab : V × V) (hab : ab ∈ S.offDiag) :
          p ab*(p ab-1) ≤ 2*p ab+3*(2*p ab-h ab.2) := by
        have hh := hReg ab.2 (mem_offDiag.mp hab).2.1
        have hp := (overlapSize ab).2
        rw [hh]
        exact rectangle_upper_regular ⟨p ab, by omega⟩
      have s := sum_le_sum each
      simp only [sum_add_distrib, ← mul_sum, sumP] at s
      change Q ≤ 2*(2*P)+3*C at s
      omega
    · push Not at hReg
      obtain ⟨a,ha,hne⟩ := hReg
      let bump (a : V) : ℕ := if h a = 6 then 0 else 1
      have bumpTotal : 1 ≤ ∑ b ∈ S, bump b := by
        have lo := single_le_sum (f := bump) (fun _ _ => Nat.zero_le _) ha
        simpa [bump, hne] using lo
      have s := sum_le_sum (s := S) fun a _ => (tangent a).2
      simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id, size] at s
      change 11*H+(∑ a ∈ S, bump a) ≤ H₂+11*36 at s
      have even : H₂ = 2*∑ a ∈ S, (h a).choose 2 := by
        rw [mul_sum]
        exact sum_congr rfl fun a _ =>
          (incidence_moment_point 0 ⟨h a, by have := hCap a; omega⟩ (Fin.zero_le _)).1
      omega

end N5Reduction
