import IndependentCoreRows
import Erdos23Dense

/-! A cut with loss close to 25 limits all degrees in its complementary core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem core_order (S : Finset V) (size : S.card = 12) : Sᶜ.card = 13 := by
  rw [card_compl, size]
  decide

private theorem induced_degreeOn (G : SimpleGraph V) (T : Finset V) (y : ↥(T : Set V)) :
    (G.induce (T : Set V)).degree y = degreeOn G T y := by
  rw [← card_neighborFinset_eq_degree, neighborFinset_eq_filter, card_filter]
  exact (sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl) (w G y)).symm

theorem induced_degree_sum (G : SimpleGraph V) (T : Finset V) :
    (∑ y ∈ T, degreeOn G T y) = 2 * (G.induce (T : Set V)).edgeFinset.card := by
  rw [← (G.induce (T : Set V)).sum_degrees_eq_twice_card_edges]
  simp only [induced_degreeOn]
  exact sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl) (degreeOn G T)

private theorem induced_square_sum (G : SimpleGraph V) (T : Finset V) :
    (∑ y, (G.induce (T : Set V)).degree y ^ 2) = ∑ y ∈ T, (degreeOn G T y)^2 := by
  simp only [induced_degreeOn]
  exact (sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl)
    (fun y => (degreeOn G T y)^2)).symm

/-- Moving an independent set out of the core bounds its aggregate gain. -/
theorem independentCore_switch_bound (G : SimpleGraph V) (S A : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (indA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (inside : A ⊆ Sᶜ) (bad : ∀ c, 52 ≤ loss G c univ) :
    52 + 4*(∑ x ∈ A, degreeOn G Sᶜ x) ≤
      2*(G.induce (Sᶜ : Finset V)).edgeFinset.card + 2*(∑ x ∈ A, G.degree x) := by
  have dis : Disjoint S A := disjoint_compl_right.mono_right inside
  have switched := Erdos23Dense.cut_switch_independent G S A ind indA dis
  have lower := bad (Erdos23Dense.side (S ∪ A))
  have whole := coreProfile_edge_count G S ind
  change 2*(∑ x ∈ S, (coreProfile G Sᶜ x).card) + (∑ x ∈ Sᶜ, degreeOn G Sᶜ x) = _ at whole
  rw [induced_degree_sum] at whole
  have sumS : (∑ x ∈ S, (coreProfile G Sᶜ x).card) = ∑ x ∈ S, G.degree x :=
    sum_congr rfl (fun _ hx => card_coreProfile_compl G S ind hx)
  rw [sumS] at whole
  have partition : (∑ x ∈ A, degreeOn G S x) + (∑ x ∈ A, degreeOn G Sᶜ x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold degreeOn
    rw [sum_add_sum_compl, ← Erdos23Dense.degreeOn_eq_degree]
    rfl
  omega

private theorem independentCore_degree_bound (G : SimpleGraph V) (S : Finset V) (e cap : ℕ)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (degreeCap : ∀ x, G.degree x ≤ 9)
    (bad : ∀ c, 52 ≤ loss G c univ) (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = e)
    (range : 2*e + 18 < 52 + 4*(cap+1)) {y : V} (hy : y ∈ Sᶜ) :
    degreeOn G Sᶜ y ≤ cap := by
  have single : ∀ x ∈ ({y} : Finset V), ∀ z ∈ ({y} : Finset V), ¬ G.Adj x z := by
    simp
  have switched := independentCore_switch_bound G S {y} ind single (singleton_subset_iff.mpr hy) bad
  rw [sum_singleton, sum_singleton, edges] at switched
  have := degreeCap y
  omega

private theorem eq_at_each_of_total {α : Type*} {U : Finset α} {a b : α → ℕ}
    (total : (∑ x ∈ U, a x) = ∑ x ∈ U, b x)
    (pointwise : ∀ x ∈ U, a x ≤ b x) {x : α} (hx : x ∈ U) : a x = b x := by
  by_contra different
  have strict := sum_lt_sum pointwise ⟨x,hx,lt_of_le_of_ne (pointwise x hx) different⟩
  omega

theorem independentCore_26_regular (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (cap : ∀ x, G.degree x ≤ 9)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 26) :
    ∀ y, (G.induce (Sᶜ : Finset V)).degree y = 4 := by
  intro y
  rw [induced_degreeOn]
  apply eq_at_each_of_total (U := Sᶜ) (b := fun _ => 4) _ _ y.property
  · rw [induced_degree_sum, edges, sum_const, nsmul_eq_mul, core_order S size]
    decide
  · exact fun _ hz => independentCore_degree_bound G S 26 4 ind cap bad edges (by decide) hz

private theorem sum_capped_core {d : V → ℕ} (T : Finset V) (c : ℕ) :
    (∑ y ∈ T, if d y = 5 then c+1 else c) = T.card*c + (T.filter (fun y => d y = 5)).card := by
  have split (y : V) : (if d y = 5 then c+1 else c) = c + (if d y = 5 then 1 else 0) := by
    split <;> simp_all
  simp_rw [split, sum_add_distrib, sum_const, nsmul_eq_mul, card_filter]
  rfl

private theorem square_degrees_of_box {d : V → ℕ} (T : Finset V)
    (cap : ∀ y ∈ T, d y ≤ 5)
    (solid : ∀ y ∈ T, 4 ≤ d y) :
    (∑ y ∈ T, (d y)^2) = T.card*16 + 9*(T.filter (fun y => d y = 5)).card := by
  calc
    _ = ∑ y ∈ T, (16 + 9*(if d y = 5 then 1 else 0)) := by
      apply sum_congr rfl
      intro y hy
      have top := cap y hy
      have bottom := solid y hy
      interval_cases h : d y <;> decide
    _ = _ := by
      rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, card_filter]
      rfl

theorem independentCore_27_degree_shape (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27) :
    let B := G.induce (Sᶜ : Finset V)
    (∀ y, 4 ≤ B.degree y ∧ B.degree y ≤ 5) ∧
      (∀ x y, x ≠ y → B.degree x = 5 → B.degree y = 5 → B.Adj x y) ∧
      (∑ y, B.degree y ^ 2) = 226 := by
  let d := degreeOn G Sᶜ
  let T := Sᶜ
  let Q := T.filter (fun y => d y = 5)
  have localCap (y : V) (hy : y ∈ T) : d y ≤ 5 :=
    independentCore_degree_bound G S 27 5 ind cap bad edges (by decide) hy
  have pairwise : (↑Q : Set V).Pairwise G.Adj := by
    intro x hx y hy different
    by_contra adj
    have hx' : x ∈ T ∧ d x = 5 := mem_filter.mp hx
    have hy' : y ∈ T ∧ d y = 5 := mem_filter.mp hy
    have pair : ∀ u ∈ ({x,y} : Finset V), ∀ v ∈ ({x,y} : Finset V), ¬ G.Adj u v := by
      simp only [mem_insert, mem_singleton]
      intro u hu v hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact G.loopless.irrefl _
      · exact adj
      · exact fun h => adj h.symm
      · exact G.loopless.irrefl _
    have inside : ({x,y} : Finset V) ⊆ T := by simp [insert_subset_iff, hx'.1, hy'.1]
    have sw := independentCore_switch_bound G S {x,y} ind pair inside bad
    rw [sum_insert (by simpa using different), sum_insert (by simpa using different),
      sum_singleton, sum_singleton, edges] at sw
    change 52 + 4*(d x + d y) ≤ 54 + 2*(G.degree x + G.degree y) at sw
    have cx := cap x
    have cy := cap y
    omega
  have small : Q.card ≤ 2 := by
    by_contra! large
    obtain ⟨R, subset, card⟩ := exists_subset_card_eq (show 3 ≤ Q.card by omega)
    exact tf R ⟨pairwise.mono (show (↑R : Set V) ⊆ Q from subset), card⟩
  let b (y : V) := if d y = 5 then 5 else 4
  have pt (y : V) (hy : y ∈ T) : d y ≤ b y := by
    have h := localCap y hy
    unfold b
    split <;> omega
  have dSum : (∑ y ∈ T, d y) = 54 := by rw [induced_degree_sum G T, edges]
  have bSum : (∑ y ∈ T, b y) = 52 + Q.card := by
    change (∑ y ∈ T, if d y = 5 then 4+1 else 4) = _
    rw [sum_capped_core, core_order S size]
  have total := sum_le_sum pt
  rw [dSum, bSum] at total
  have extents : Q.card = 2 := by omega
  have pointwise (y : V) (hy : y ∈ T) : d y = b y :=
    eq_at_each_of_total (dSum.trans (by rw [bSum, extents])) pt hy
  have solid (y : V) (hy : y ∈ T) : 4 ≤ d y := by
    rw [pointwise y hy]
    unfold b
    split <;> decide
  refine ⟨?_, ?_, ?_⟩
  · intro y
    rw [induced_degreeOn]
    exact ⟨solid y y.property, localCap y y.property⟩
  · intro x y different hx hy
    rw [induced_degreeOn] at hx hy
    exact pairwise (show (x : V) ∈ Q from mem_filter.mpr ⟨x.property,hx⟩)
      (show (y : V) ∈ Q from mem_filter.mpr ⟨y.property,hy⟩)
      (fun eq => different (Subtype.ext eq))
  · change (∑ y, (G.induce (T : Set V)).degree y ^ 2) = 226
    rw [induced_square_sum, square_degrees_of_box T localCap solid, core_order S size]
    change 13*16 + 9*Q.card = 226
    rw [extents]

theorem independentCore_27_squares (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 27) :
    (∑ y, (G.induce (Sᶜ : Finset V)).degree y ^ 2) = 226 :=
  (independentCore_27_degree_shape G S size tf ind cap bad edges).2.2

theorem independentCore_28_squares (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (bad : ∀ c, 52 ≤ loss G c univ)
    (edges : (G.induce (Sᶜ : Finset V)).edgeFinset.card = 28) :
    (∀ y ∈ Sᶜ, degreeOn G Sᶜ y ≤ 5) ∧
      ((∑ y, (G.induce (Sᶜ : Finset V)).degree y ^ 2) = 244 ∨
        (∑ y, (G.induce (Sᶜ : Finset V)).degree y ^ 2) = 246) := by
  let T := Sᶜ
  let d := degreeOn G T
  let Q := T.filter (fun y => d y = 5)
  have localCap (y : V) (hy : y ∈ T) : d y ≤ 5 :=
    independentCore_degree_bound G S 28 5 ind cap bad edges (by decide) hy
  refine ⟨localCap, ?_⟩
  have count : Q.card ≤ 5 := by
    by_contra! large
    obtain ⟨A, inside, three, free⟩ := Erdos23Dense.independent_triple G tf Q large
    have sw := independentCore_switch_bound G S A ind free
      (inside.trans (filter_subset _ _)) bad
    have dA : (∑ y ∈ A, d y) = 15 := by
      calc
        _ = ∑ _y ∈ A, 5 := sum_congr rfl (fun y hy => (mem_filter.mp (inside hy)).2)
        _ = _ := by simp [three]
    have degA : (∑ y ∈ A, G.degree y) ≤ 27 := by
      calc
        _ ≤ ∑ _y ∈ A, 9 := sum_le_sum (fun y _ => cap y)
        _ = _ := by simp [three]
    change 52 + 4*(∑ y ∈ A, d y) ≤ 2*(G.induce (Sᶜ : Finset V)).edgeFinset.card +
      2*(∑ y ∈ A, G.degree y) at sw
    rw [dA, edges] at sw
    omega
  have dSum : (∑ y ∈ T, d y) = 56 := by rw [induced_degree_sum G T, edges]
  have balance : 56 + (∑ y ∈ T, (4-d y)) = 52 + Q.card := by
    have one (x : V) (hx : x ∈ T) : d x + (4-d x) = if d x = 5 then 4+1 else 4 := by
      have cap := localCap x hx
      split <;> omega
    have h := sum_congr (s₁ := T) rfl one
    rw [sum_add_distrib, dSum, sum_capped_core, core_order S size] at h
    exact h
  have solid (x : V) (hx : x ∈ T) : 3 ≤ d x := by
    have h : 4-d x ≤ ∑ y ∈ T, (4-d y) :=
      single_le_sum (f := fun y => 4-d y) (fun _ _ => Nat.zero_le _) hx
    omega
  have point (x : V) (hx : x ∈ T) :
      d x ^ 2 + 7*(4-d x) = 16 + 9*(if d x = 5 then 1 else 0) := by
    have top := localCap x hx
    have bot := solid x hx
    interval_cases h : d x <;> decide
  have summed := sum_congr (s₁ := T) rfl point
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← card_filter] at summed
  rw [show T.card = 13 from core_order S size] at summed
  change (∑ x ∈ T, d x ^ 2) + 7*(∑ x ∈ T, (4-d x)) = 208 + 9*Q.card at summed
  rw [induced_square_sum]
  change (∑ x ∈ T, d x ^ 2) = 244 ∨ (∑ x ∈ T, d x ^ 2) = 246
  omega

end N5Reduction
