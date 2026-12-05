import Erdos23N5Reduction

/-! Extend a cut of the complement of an independent set by optimizing each uncolored vertex. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

noncomputable def colorDegree (G : SimpleGraph V) (T : Finset V) (c : Col)
    (x : V) (b : Fin 2) : ℕ :=
  ∑ y ∈ T, if c y = b then w G x y else 0

theorem exists_loss_extend_independent (G : SimpleGraph V) (S T : Finset V)
    (disjoint : Disjoint S T) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (c : Col) :
    ∃ f : Col, (∀ y ∈ T, f y = c y) ∧
      loss G f (S ∪ T) =
        loss G c T + 2 * ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
  let chooseColor (x : V) : Fin 2 :=
    if colorDegree G T c x 0 ≤ colorDegree G T c x 1 then 0 else 1
  let f (x : V) : Fin 2 := if x ∈ S then chooseColor x else c x
  have agree (x : V) (hx : x ∈ T) : f x = c x := by
    have hnot : x ∉ S := fun hs => Finset.disjoint_left.1 disjoint hs hx
    simp [f, hnot]
  refine ⟨f, agree, ?_⟩
  have insideS : (∑ x ∈ S, ∑ y ∈ S, mono G f x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [mono, w, independent x hx y hy]
  have insideT : (∑ x ∈ T, ∑ y ∈ T, mono G f x y) = loss G c T := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [mono, mono, agree x hx, agree y hy]
  have cross : (∑ x ∈ S, ∑ y ∈ T, mono G f x y) =
      ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
    apply sum_congr rfl
    intro x hx
    have hcost : (∑ y ∈ T, mono G f x y) = colorDegree G T c x (chooseColor x) := by
      unfold colorDegree
      apply sum_congr rfl
      intro y hy
      rw [mono, agree y hy]
      have fx : f x = chooseColor x := if_pos hx
      simp only [fx, eq_comm (a := chooseColor x)]
    rw [hcost]
    by_cases h : colorDegree G T c x 0 ≤ colorDegree G T c x 1
    · simp [chooseColor, h]
    · simp [chooseColor, h, min_eq_right (le_of_not_ge h)]
  have crossSym : (∑ x ∈ T, ∑ y ∈ S, mono G f x y) =
      ∑ x ∈ S, ∑ y ∈ T, mono G f x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [mono, eq_comm (a := f x), w, G.adj_comm]
  simp only [loss, total]
  simp only [sum_union disjoint, sum_add_distrib, insideS, crossSym, insideT, zero_add]
  change _ = loss G c T + _
  rw [cross]
  omega

end N5Reduction
