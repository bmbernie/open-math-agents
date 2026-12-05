import DenseEnumeration

/-! Local inequalities from the absence of a graph-template map after deleting vertices. -/

namespace Erdos23Template

open Finset Erdos23Enumeration

def NoMapAfter {n : ℕ} {T : Type*} (A : AdjMatrix n) (rel : T → T → Prop) (k : ℕ) : Prop :=
  ∀ excluded : Finset (Fin n), excluded.card = k → ∀ g : Fin n → T,
    ¬ ∀ u v, u ∉ excluded → v ∉ excluded → A u v = true → rel (g u) (g v)

/-- Unordered edges outside the excluded set whose labels do not satisfy the template. -/
def badEdges {n : ℕ} {T : Type*} (A : AdjMatrix n) (rel : T → T → Prop) [DecidableRel rel]
    (g : Fin n → T) (excluded : Finset (Fin n)) : Finset (Fin n × Fin n) :=
  univ.filter fun (u, v) => u < v ∧ u ∉ excluded ∧ v ∉ excluded ∧ A u v = true ∧ ¬ rel (g u) (g v)

theorem badEdges_card_add_deleted {n k : ℕ} {T : Type*} (A : AdjMatrix n)
    (rel : T → T → Prop) [DecidableRel rel] (symmRel : ∀ a b, rel a b ↔ rel b a)
    (hs : Symmetric A) (hl : Loopless A) (fit : k ≤ n) (noHom : NoMapAfter A rel k)
    (g : Fin n → T) (excluded : Finset (Fin n)) :
    k + 1 ≤ (badEdges A rel g excluded).card + excluded.card := by
  classical
  by_contra! few
  let C := excluded ∪ (badEdges A rel g excluded).image Prod.fst
  have hC : C.card ≤ k := by
    have imageCard : ((badEdges A rel g excluded).image Prod.fst).card ≤
        (badEdges A rel g excluded).card := card_image_le
    have unionCard := card_union_le excluded ((badEdges A rel g excluded).image Prod.fst)
    change C.card ≤ _ at unionCard
    omega
  have kn : k ≤ (univ : Finset (Fin n)).card := by simpa
  obtain ⟨D, hCD, _, hD⟩ := exists_subsuperset_card_eq (subset_univ C) hC kn
  apply noHom D hD g
  have respects {u v : Fin n} (huv : u < v) (hu : u ∉ D) (hv : v ∉ D)
      (edge : A u v = true) : rel (g u) (g v) := by
    by_contra invalid
    have contained {w} (hw : w ∈ excluded) : w ∈ D := hCD (mem_union_left _ hw)
    have bad : (u, v) ∈ badEdges A rel g excluded :=
      mem_filter.mpr ⟨mem_univ _, huv, hu ∘ contained, hv ∘ contained, edge, invalid⟩
    exact hu (hCD (mem_union_right _ (mem_image_of_mem Prod.fst bad)))
  intro u v hu hv edge
  rcases lt_trichotomy u v with h | h | h
  · exact respects h hu hv edge
  · subst v
    rw [hl u] at edge
    contradiction
  · exact (symmRel _ _).mp (respects h hv hu ((hs v u).trans edge))

/-- Express the template restriction as a count of ordered edges. -/
theorem badEdges_ordered_add_deleted {n k : ℕ} {T : Type*} (A : AdjMatrix n)
    (rel : T → T → Prop) [DecidableRel rel] (symmRel : ∀ a b, rel a b ↔ rel b a)
    (hs : Symmetric A) (hl : Loopless A) (fit : k ≤ n) (noHom : NoMapAfter A rel k)
    (g : Fin n → T) (excluded : Finset (Fin n)) :
    2 * (k + 1) ≤ (∑ i, ∑ j, if i ∉ excluded ∧ j ∉ excluded ∧ A i j = true ∧
      ¬ rel (g i) (g j) then (1 : ℕ) else 0) + 2 * excluded.card := by
  classical
  let P (i j : Fin n) := i ∉ excluded ∧ j ∉ excluded ∧ A i j = true ∧ ¬ rel (g i) (g j)
  let above (i j : Fin n) : ℕ := if i < j ∧ P i j then 1 else 0
  have symm (i j : Fin n) : P i j ↔ P j i := by
    simp only [P, hs i j, symmRel (g i) (g j), and_left_comm]
  have point (i j : Fin n) : (if P i j then (1 : ℕ) else 0) = above i j + above j i := by
    rcases lt_trichotomy i j with hij | hij | hij
    · simp [above, hij, hij.not_gt]
    · subst j
      simp [above, P, hl i]
    · simp [above, hij, hij.not_gt, symm i j]
  have split : (∑ i, ∑ j, if P i j then (1 : ℕ) else 0) = (∑ i, ∑ j, above i j) * 2 := by
    simp_rw [point, sum_add_distrib]
    rw [sum_comm (f := fun i j => above j i), Nat.mul_two]
  have coordinate : (∑ i, ∑ j, above i j) = (badEdges A rel g excluded).card := by
    rw [badEdges, card_filter, ← Finset.sum_product']
    rfl
  change 2 * (k + 1) ≤ (∑ i, ∑ j, if P i j then (1 : ℕ) else 0) + 2 * excluded.card
  rw [split, coordinate]
  have lower := badEdges_card_add_deleted A rel symmRel hs hl fit noHom g excluded
  omega

end Erdos23Template
