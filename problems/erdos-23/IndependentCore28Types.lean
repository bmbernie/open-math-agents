import IndependentCoreOverlapBounds
import IndependentCoreHighEleven

/-! Degree and neighborhood constraints for a twenty-eight-edge complementary core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem saturated_profile_dominates (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    {a y : V} (ha : a ∈ S) (hy : y ∈ Sᶜ) (missing : y ∉ coreProfile G Sᶜ a) :
    ∃ z ∈ coreProfile G Sᶜ a, G.Adj y z := by
  have ne : a ≠ y := fun h => (mem_compl.mp hy) (h ▸ ha)
  have no : ¬ G.Adj a y := fun h => missing (mem_filter.mpr ⟨hy,h⟩)
  obtain ⟨z,haz,hyz⟩ := saturated a y ne no
  have hz : z ∈ Sᶜ := mem_compl.mpr fun hs => ind a ha z hs haz
  exact ⟨z,mem_filter.mpr ⟨hz,haz⟩,hyz⟩

theorem saturated_profile_eq_of_subset (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    {a b : V} (ha : a ∈ S) (sub : coreProfile G Sᶜ a ⊆ coreProfile G Sᶜ b) :
    coreProfile G Sᶜ a = coreProfile G Sᶜ b := by
  apply le_antisymm sub
  intro y hy
  by_contra missing
  obtain ⟨z,hz,adj⟩ := saturated_profile_dominates G S ind saturated ha (mem_filter.mp hy).1 missing
  exact coreProfile_independent G tf Sᶜ b y hy z (sub hz) adj

theorem saturated_positive_core_degree (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    {y : V} (hy : y ∈ Sᶜ) : 0 < degreeOn G Sᶜ y := by
  by_contra! low
  have none : coreProfile G Sᶜ y = ∅ := by
    apply card_eq_zero.mp
    rw [coreProfile_card_eq_degreeOn]
    omega
  have full : coreProfile G S y = S := by
    apply le_antisymm (filter_subset ..)
    intro a ha
    have adj : G.Adj y a := by
      by_contra no
      have missing : y ∉ coreProfile G Sᶜ a := fun h => no (mem_filter.mp h).2.symm
      obtain ⟨z,hz,adj⟩ := saturated_profile_dominates G S ind saturated ha hy missing
      have v : z ∈ coreProfile G Sᶜ y := mem_filter.mpr ⟨(mem_filter.mp hz).1,adj⟩
      simp [none] at v
    exact mem_filter.mpr ⟨ha,adj⟩
  have equality := congrArg Finset.card full
  rw [coreProfile_card_eq_degreeOn, size] at equality
  have degree := degreeOn_parts G S y
  have := cap y
  omega

theorem core_28_fives_card (G : SimpleGraph V) (S : Finset V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (cap : ∀ a, G.degree a ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    ((Sᶜ : Finset V).filter (fun y => degreeOn G Sᶜ y = 5)).card ≤ 5 := by
  let Q := (Sᶜ : Finset V).filter (fun y => degreeOn G Sᶜ y = 5)
  by_contra! many
  change 5 < Q.card at many
  obtain ⟨A, sub, cardA, independent⟩ := Erdos23Dense.independent_triple G tf Q (by omega)
  have inside : A ⊆ Sᶜ := sub.trans (filter_subset ..)
  have deg (y : V) (hy : y ∈ A) : degreeOn G Sᶜ y = 5 := (mem_filter.mp (sub hy)).2
  have summed := sum_congr (s₁ := A) rfl deg
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, cardA] at summed
  change (∑ y ∈ A, degreeOn G Sᶜ y) = 15 at summed
  have degreeCap := sum_le_sum (s := A) (fun y _ => cap y)
  simp only [sum_const, nsmul_eq_mul, Nat.cast_id, cardA] at degreeCap
  have cut := independentCore_switch_bound G S A ind independent inside bad
  rw [edges] at cut
  omega

theorem core_28_type_parameters (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (cap : ∀ a, G.degree a ≤ 9)
    (minimum : ∀ a, 4 ≤ G.degree a) (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    let T := Sᶜ
    let b := degreeOn G T
    let x := degreeOn G S
    let H := ∑ a ∈ S, (coreProfile G T a).card
    (∀ y ∈ T, 1 ≤ b y ∧ b y ≤ 5 ∧ 1 ≤ x y ∧
      b y ≤ x y+2 ∧ 4 ≤ b y+x y ∧ b y+x y ≤ 9) ∧
    ((∑ y ∈ T, b y) = 56) ∧ ((∑ y ∈ T, x y) = H) ∧ (H+28 = G.edgeFinset.card) ∧
    ((∑ y ∈ T, x y*(b y+2-x y)) ≤ H+22) ∧
    (∀ a ∈ S, 4 ≤ (coreProfile G T a).card ∧ (coreProfile G T a).card ≤ 8) := by
  let T := Sᶜ
  let b := degreeOn G T
  let x := degreeOn G S
  let H := ∑ a ∈ S, (coreProfile G T a).card
  let J := ∑ y ∈ T, if b y = 5 then (1 : ℕ) else 0
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have vertices (y : V) (hy : y ∈ T) : 1 ≤ b y ∧ b y ≤ 5 ∧ 1 ≤ x y ∧
      b y ≤ x y+2 ∧ 4 ≤ b y+x y ∧ b y+x y ≤ 9 := by
    have lo := saturated_positive_core_degree G S size ind cap saturated hy
    change 0 < b y at lo
    have sw := bounds_of_single_switch G S ind bad hy
    rw [edges] at sw
    change 26+b y ≤ 28+x y at sw
    have split := degreeOn_parts G S y
    change x y+b y = G.degree y at split
    have := cap y
    have := minimum y
    omega
  have bSum : (∑ y ∈ T, b y) = 56 := by
    have s := induced_degree_sum G T
    change (∑ y ∈ T, b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at s
    simpa only [edges] using s
  have Hdegree : H = ∑ a ∈ S, G.degree a :=
    sum_congr rfl fun a ha => card_coreProfile_compl G S ind ha
  have xSum : (∑ y ∈ T, x y) = H := by
    rw [Hdegree]
    exact complementary_degree_sum G S ind
  have mSum : H+28 = G.edgeFinset.card := by
    simpa only [edges, ← Hdegree] using core_edges_and_degrees G S ind
  have Fsum : (∑ y ∈ T, x y*(b y+2-x y)) ≤ H+22 := by
    have bound := core_clipped_sum G S tf ind bad
    rw [edges, size, ← Hdegree] at bound
    change 26*11+(∑ y ∈ T, x y*(b y+2-x y)) ≤ 11*28+H at bound
    omega
  have deficit (W : Finset V) (wsub : W ⊆ T) :
      (∑ y ∈ W, (4-b y))+(∑ y ∈ W,b y) = W.card*4+∑ y ∈ W, (if b y = 5 then 1 else 0) := by
    have point (y : V) (hy : y ∈ W) : 4-b y+b y = 4+(if b y = 5 then 1 else 0) := by
      have cap := (vertices y (wsub hy)).2.1
      split <;> omega
    simpa only [sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id] using
      sum_congr (s₁ := W) rfl point
  have jCap : J ≤ 5 := by
    have bound := core_28_fives_card G S tf ind cap bad edges
    rw [card_filter] at bound
    exact bound
  have profiles (a : V) (ha : a ∈ S) :
      4 ≤ (coreProfile G T a).card ∧ (coreProfile G T a).card ≤ 8 := by
    let I := coreProfile G T a
    have sub : I ⊆ T := filter_subset ..
    have dI := deficit I sub
    have dT := deficit T (by rfl)
    change (∑ y ∈ T, (4-b y))+(∑ y ∈ T,b y) = T.card*4+J at dT
    rw [bSum,sizeT] at dT
    have dBound : (∑ y ∈ I, (4-b y)) ≤ ∑ y ∈ T, (4-b y) := sum_le_sum_of_subset sub
    have loss := core_loss_of_independent_side G sub (coreProfile_independent G tf T a)
    change _+2*(∑ y ∈ I,b y) = 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card at loss
    rw [edges] at loss
    exact ⟨by rw [card_coreProfile_compl G S ind ha]; exact minimum a, by change I.card ≤ 8; omega⟩
  exact ⟨vertices,bSum,xSum,mSum,Fsum,profiles⟩

end N5Reduction
