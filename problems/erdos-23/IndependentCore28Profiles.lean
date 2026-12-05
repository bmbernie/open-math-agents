import IndependentCore28Types
import IndependentCoreBalancedFour
import LargeIndependentSetCut

/-! Constraints on the composition of an individual profile in the 28-edge core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem core_28_fives_independent_card (G : SimpleGraph V) (S A : Finset V)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28)
    (inside : A ⊆ Sᶜ) (free : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b)
    (five : ∀ a ∈ A, degreeOn G Sᶜ a = 5) : A.card ≤ 2 := by
  have incidence := sum_congr (s₁ := A) rfl five
  have degree := sum_le_sum (s := A) fun y _ => cap y
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at incidence degree
  change (∑ y ∈ A, degreeOn G Sᶜ y) = A.card*5 at incidence
  have cut := independentCore_switch_bound G S A ind free inside bad
  rw [edges,incidence] at cut
  omega

theorem profile_mixed_incidence (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ) {a : V} (ha : a ∈ S) :
    let T := Sᶜ
    let I := coreProfile G T a
    2*(∑ y ∈ I, degreeOn G T y)+26 ≤
      8*I.card+(G.induce (T : Set V)).edgeFinset.card := by
  let T := Sᶜ
  let I := coreProfile G T a
  let b := degreeOn G T
  let x := degreeOn G S
  have point (y : V) : 2*b y+2 ≤ 9+coreMixedGain G S y := by
    have part := degreeOn_parts G S y
    change x y+b y = G.degree y at part
    have gain : coreMixedGain G S y = b y+2-x y := rfl
    have := cap y
    omega
  have sum := sum_le_sum (s := I) fun y _ => point y
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, Nat.cast_id] at sum
  change 2*(∑ y ∈ I,b y)+I.card*2 ≤ I.card*9+(∑ y ∈ I, coreMixedGain G S y) at sum
  have cut := core_clipped_profile G S tf ind bad ha
  rw [← card_coreProfile_compl G S ind ha] at cut
  change 26+(∑ y ∈ I, coreMixedGain G S y) ≤ (G.induce (T : Set V)).edgeFinset.card+I.card at cut
  change 2*(∑ y ∈ I,b y)+26 ≤ 8*I.card+(G.induce (T : Set V)).edgeFinset.card
  omega

theorem profile_28_admissible (G : SimpleGraph V) (S : Finset V) (size : S.card = 11)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) {a : V} (ha : a ∈ S) :
    let T := Sᶜ
    let I := coreProfile G T a
    let h := I.card
    let K := ∑ y ∈ I, degreeOn G T y
    let F := I.filter (fun y => degreeOn G T y = 5)
    4 ≤ h ∧ h ≤ 8 ∧ 14-h ≤ K ∧ K ≤ 28 ∧
      4*(28-K) ≤ (14-h)^2 ∧ 2*K ≤ 8*h+2 ∧
      (∑ y ∈ I, coreMixedGain G S y) ≤ h+2 ∧ F.card ≤ 2 := by
  classical
  let T := Sᶜ
  let I := coreProfile G T a
  let K := ∑ y ∈ I, degreeOn G T y
  let V' := ↥(T : Set V)
  let B := G.induce (T : Set V)
  let J : Finset V' := univ.filter (fun y => G.Adj a y)
  have sub : I ⊆ T := filter_subset ..
  have free := coreProfile_independent G tf T a
  have types := core_28_type_parameters G S size tf ind cap minimum bad saturated edges
  obtain ⟨minH,maxH⟩ : 4 ≤ I.card ∧ I.card ≤ 8 := types.2.2.2.2.2 a ha
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have order' : Fintype.card V' = 14 := by simp [V',sizeT]
  have index (f : V → ℕ) : (∑ y : V', f y) = ∑ y ∈ T, f y :=
    (sum_subtype T (p := fun y => y ∈ (T : Set V)) (fun _ => Iff.rfl) f).symm
  have jCard : J.card = I.card := by
    rw [show J = univ.filter (fun y : V' => G.Adj a y) from rfl,
      show I = T.filter (G.Adj a) from rfl, card_filter, card_filter]
    exact index (fun y => if G.Adj a y then 1 else 0)
  have degB (y : V') : B.degree y = degreeOn G T y := by
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact index (w G y)
  have incidence : (∑ y ∈ J, B.degree y) = K := by
    unfold J K I
    simp only [sum_filter, degB, coreProfile]
    exact index (fun y => if G.Adj a y then degreeOn G T y else 0)
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have freeB (y : V') (hy : y ∈ J) (z : V') (hz : z ∈ J) : ¬ B.Adj y z := by
    exact free y (mem_filter.mpr ⟨y.property,(mem_filter.mp hy).2⟩)
      z (mem_filter.mpr ⟨z.property,(mem_filter.mp hz).2⟩)
  have jComp : Jᶜ.card = 14-I.card := by rw [card_compl, order', jCard]
  have mantle := Erdos23Catalogue.independent_incidence_bound B tfB J freeB (by rw [jComp]; omega)
  change (∑ y ∈ J, B.degree y) ≤ (G.induce (Sᶜ : Finset V)).edgeFinset.card ∧
    4*((G.induce (Sᶜ : Finset V)).edgeFinset.card-∑ y ∈ J, B.degree y) ≤ Jᶜ.card^2 at mantle
  rw [incidence,edges,jComp] at mantle
  have lowK : 14-I.card ≤ K := by
    let R := T \ I
    have d (y : V) (hy : y ∈ R) : 1 ≤ degreeOn G I y := by
      obtain ⟨z,hz,adj⟩ := saturated_profile_dominates G S ind saturated ha
        (mem_sdiff.mp hy).1 (mem_sdiff.mp hy).2
      rw [← coreProfile_card_eq_degreeOn]
      exact card_pos.mpr ⟨z,mem_filter.mpr ⟨hz,adj⟩⟩
    have sum := sum_le_sum (s := R) d
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,mul_one] at sum
    have cardR : R.card = 14-I.card := by rw [card_sdiff_of_subset sub,sizeT]
    rw [cardR] at sum
    have lift : (∑ y ∈ R, degreeOn G I y) ≤ ∑ y ∈ T, degreeOn G I y :=
      sum_le_sum_of_subset sdiff_subset
    rw [← degree_incidence_transpose G T I] at lift
    exact sum.trans lift
  have mixed := profile_mixed_incidence G S tf ind cap bad ha
  change 2*K+26 ≤ 8*I.card+(G.induce (Sᶜ : Finset V)).edgeFinset.card at mixed
  rw [edges] at mixed
  have gain := core_clipped_profile G S tf ind bad ha
  rw [edges, ← card_coreProfile_compl G S ind ha] at gain
  change 26+(∑ y ∈ I, coreMixedGain G S y) ≤ 28+I.card at gain
  let F := I.filter fun y => degreeOn G T y = 5
  have sf : F ⊆ I := filter_subset ..
  have few : F.card ≤ 2 :=
    core_28_fives_independent_card G S F ind cap bad edges (sf.trans sub)
      (fun y hy z hz => free y (sf hy) z (sf hz)) (fun y hy => (mem_filter.mp hy).2)
  change 4 ≤ I.card ∧ I.card ≤ 8 ∧ 14-I.card ≤ K ∧ K ≤ 28 ∧
    4*(28-K) ≤ (14-I.card)^2 ∧ 2*K ≤ 8*I.card+2 ∧
    (∑ y ∈ I, coreMixedGain G S y) ≤ I.card+2 ∧ F.card ≤ 2
  exact ⟨minH,maxH,lowK,mantle.1,mantle.2,by omega,by omega,few⟩

end N5Reduction
