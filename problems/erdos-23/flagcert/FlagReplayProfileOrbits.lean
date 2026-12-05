import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

namespace Erdos23Enumeration

open Finset

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

private noncomputable def labelPreservingPermEquiv (f g : α → β) :
    {p : Equiv.Perm α // ∀ i, f (p i) = g i} ≃
      (∀ b : β, {i // g i = b} ≃ {i // f i = b}) where
  toFun p b := p.1.subtypeEquiv (fun i => by rw [p.2])
  invFun q :=
    ⟨(Equiv.sigmaFiberEquiv g).symm.trans
      ((Equiv.sigmaCongrRight q).trans (Equiv.sigmaFiberEquiv f)),
      fun i => (q (g i) ⟨i, rfl⟩).2⟩
  left_inv p := Subtype.ext (Equiv.ext fun _ => rfl)
  right_inv q := by
    funext b
    apply Equiv.ext
    intro i
    obtain ⟨i, rfl⟩ := i
    rfl

private theorem card_equiv_eq_factorial {γ δ : Type*} [Fintype γ] [Fintype δ]
    [DecidableEq γ] [DecidableEq δ]
    (size : Fintype.card γ = Fintype.card δ) :
    Fintype.card (γ ≃ δ) = (Fintype.card γ).factorial := by
  classical
  let p := Fintype.equivOfCardEq size
  have e : (γ ≃ δ) ≃ Equiv.Perm γ :=
    Equiv.equivCongr (Equiv.refl γ) p.symm
  rw [Fintype.card_congr e, Fintype.card_perm]

private theorem card_labelPreservingPerm (f g : α → β) :
    Fintype.card {p : Equiv.Perm α // ∀ i, f (p i) = g i} =
      if ∀ b, Fintype.card {i // g i = b} = Fintype.card {i // f i = b}
      then ∏ b, (Fintype.card {i // g i = b}).factorial else 0 := by
  classical
  by_cases sizes : ∀ b, Fintype.card {i // g i = b} = Fintype.card {i // f i = b}
  · rw [if_pos sizes, Fintype.card_congr (labelPreservingPermEquiv f g), Fintype.card_pi]
    exact prod_congr rfl fun b _ => card_equiv_eq_factorial (sizes b)
  · rw [if_neg sizes]
    apply Fintype.card_eq_zero_iff.mpr
    exact ⟨fun p => sizes fun b => Fintype.card_congr ((labelPreservingPermEquiv f g) p b)⟩

/-- Group root orders by the labels they induce, with multiplicity equal to the product
of the factorials of the sizes of the label classes. -/
theorem sum_labelPerm (f : α → β) (score : (α → β) → ℤ) :
    (∑ p : Equiv.Perm α, score (f ∘ p)) =
      ∑ g : α → β,
        if ∀ b, Fintype.card {i // g i = b} = Fintype.card {i // f i = b}
        then ((∏ b, (Fintype.card {i // g i = b}).factorial : ℕ) : ℤ) * score g
        else 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to
    (g := fun p : Equiv.Perm α => f ∘ p)
    (fun _ _ => mem_univ _) (fun p => score (f ∘ p))]
  apply sum_congr rfl
  intro g _
  have constant :
      (∑ p ∈ univ.filter (fun p : Equiv.Perm α => f ∘ p = g), score (f ∘ p)) =
      ∑ _p : {p : Equiv.Perm α // ∀ i, f (p i) = g i}, score g := by
    calc
      _ = ∑ _p ∈ univ.filter (fun p : Equiv.Perm α => f ∘ p = g), score g := by
        apply sum_congr rfl
        intro p hp
        rw [(mem_filter.mp hp).2]
      _ = _ := sum_subtype _ (by intro p; simp [funext_iff]) _
  rw [constant, sum_const, card_univ, Int.nsmul_eq_mul, card_labelPreservingPerm]
  split <;> simp_all

end Erdos23Enumeration
