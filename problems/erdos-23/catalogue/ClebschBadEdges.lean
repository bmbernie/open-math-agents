import ClebschTwoDeletion
import FiniteTemplateCuts
import TemplateBadEdges

/-! Bad edges of a fixed Clebsch labeling after designated vertex deletions. -/

namespace Erdos23Clebsch

open Finset Erdos23Enumeration

private theorem adjacent_symm (a b : Fin 32) : adjacent a b ↔ adjacent b a := by
  simp only [adjacent, Nat.xor_comm a.val b.val]

theorem NoDeletionPair.noMapAfter {A : AdjMatrix 25} (noHom : NoDeletionPair A) :
    Erdos23Template.NoMapAfter A adjacent 2 := by
  intro U hU g hom
  obtain ⟨x, y, hxy, rfl⟩ := card_eq_two.mp hU
  exact noHom ⟨x, y, g, hxy, fun v w hvx hvy hwx hwy edge =>
    hom v w (by simp [hvx, hvy]) (by simp [hwx, hwy]) edge⟩

/-- Edges outside `excluded` whose endpoint labels are nonadjacent in the Clebsch graph. -/
def badEdges (A : AdjMatrix 25) (g : Fin 25 → Fin 32) (excluded : Finset (Fin 25)) :
    Finset (Fin 25 × Fin 25) :=
  Erdos23Template.badEdges A adjacent g excluded

/-- With no homomorphism after deleting two vertices, each labeling has enough bad edges
to require more than two deletions even after also removing the designated vertices. -/
theorem badEdges_card_add_deleted (A : AdjMatrix 25) (hs : Symmetric A) (hl : Loopless A)
    (noHom : NoDeletionPair A) (g : Fin 25 → Fin 32) (excluded : Finset (Fin 25)) :
    3 ≤ (badEdges A g excluded).card + excluded.card :=
  Erdos23Template.badEdges_card_add_deleted A adjacent adjacent_symm hs hl (by decide)
    noHom.noMapAfter g excluded

/-- The bad-edge constraint in the ordered-edge convention used by flag rows. -/
theorem badEdges_ordered_add_deleted (A : AdjMatrix 25) (hs : Symmetric A) (hl : Loopless A)
    (noHom : NoDeletionPair A) (g : Fin 25 → Fin 32) (excluded : Finset (Fin 25)) :
    6 ≤ (∑ i, ∑ j, if i ∉ excluded ∧ j ∉ excluded ∧ A i j = true ∧
      ¬ adjacent (g i) (g j) then (1 : ℕ) else 0) + 2 * excluded.card :=
  Erdos23Template.badEdges_ordered_add_deleted A adjacent adjacent_symm hs hl (by decide)
    noHom.noMapAfter g excluded

end Erdos23Clebsch

namespace Erdos23Catalogue

open Finset N5Reduction
open scoped Classical

/-- A coloring of the surviving vertices extends by paying at most four edges per
deleted vertex of degree at most nine. Here losses count ordered edges. -/
theorem cut_loss_after_deleting (G : SimpleGraph V) (threshold : ℕ)
    (lower : ∀ c : Col, threshold ≤ loss G c univ) (excluded : Finset V)
    (cap : ∀ v ∈ excluded, G.degree v ≤ 9) (c : Col) :
    threshold ≤ loss G c excludedᶜ + 8 * excluded.card := by
  induction excluded using Finset.induction_on generalizing c with
  | empty => simpa using lower c
  | insert x U fresh ih =>
    have hx : x ∈ Uᶜ := mem_compl.mpr fresh
    obtain ⟨c', extension⟩ := reinsert G Uᶜ hx c
    have degreeBound : degreeOn G Uᶜ x ≤ 9 := by
      calc
        degreeOn G Uᶜ x ≤ degreeOn G univ x := sum_le_sum_of_subset (subset_univ _)
        _ = G.degree x := degreeOn_univ G x
        _ ≤ 9 := cap x (mem_insert_self x U)
    have hxCap (v : V) (hv : v ∈ U) : G.degree v ≤ 9 := cap v (mem_insert_of_mem hv)
    have bound := ih hxCap c'
    rw [compl_insert, card_insert_of_notMem fresh]
    omega

end Erdos23Catalogue
