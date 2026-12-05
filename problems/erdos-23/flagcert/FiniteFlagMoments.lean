import FiniteRootedCuts
import Mathlib.Logic.Equiv.Set

/-! Integer-scaled moment rows for finite flag certificates. -/

namespace Erdos23Finite

open Finset
open scoped BigOperators

/-- Exact number of extensions of an ordered sample in arbitrary positions. -/
theorem sum_restrictEmbedding {U W X : Type*} [Fintype U] [Fintype W] [Fintype X]
    (positions : U ↪ X) (f : (U ↪ W) → ℤ) :
    (∑ e : X ↪ W, f (positions.trans e)) =
      ((Fintype.card W - Fintype.card U).descFactorial
        (Fintype.card X - Fintype.card U) : ℤ) * ∑ e, f e := by
  classical
  let S : Set X := Set.range positions
  let into : U ≃ S := Equiv.ofInjective positions positions.injective
  let reindex : U ⊕ ↥Sᶜ ≃ X := (Equiv.sumCongr into (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  let split : (X ↪ W) ≃ Σ e : U ↪ W, ↥Sᶜ ↪ ↥(Set.range e)ᶜ :=
    (Equiv.embeddingCongr reindex.symm (Equiv.refl W)).trans
      Equiv.sumEmbeddingEquivSigmaEmbeddingRestricted
  have left_part (e : X ↪ W) : (split e).1 = positions.trans e := by
    apply Function.Embedding.ext
    intro i
    rfl
  calc
    _ = ∑ p : (Σ e : U ↪ W, ↥Sᶜ ↪ ↥(Set.range e)ᶜ), f p.1 := by
      simpa only [left_part] using split.sum_comp (fun p => f p.1)
    _ = _ := by
      rw [Fintype.sum_sigma, mul_sum]
      apply sum_congr rfl
      intro e _
      simp only [sum_const, card_univ, nsmul_eq_mul, Fintype.card_embedding_eq,
        Fintype.card_compl_set, Fintype.card_range, S]

section

variable {W : Type*} [Fintype W]

/-- The contribution of one overlap to the square of a rooted flag mean. -/
def overlapProduct {r h : ℕ} (score : (Fin r ↪ W) → ℤ)
    (p : Overlap (Fin r) (Fin r)) (positions : (Fin r ⊕ Fresh p) ↪ Fin h)
    (e : Fin h ↪ W) : ℤ :=
  score (Function.Embedding.inl.trans (positions.trans e)) *
    score ((overlapRight p).trans (positions.trans e))

/-- Clear the finite normalization of a moment constraint using falling factorials.
The factor for the union of positions cancels the number of outer extensions. -/
theorem sum_weightedOverlap_nonneg {r h : ℕ}
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (score : (Fin r ↪ W) → ℤ) :
    0 ≤ ∑ e : Fin h ↪ W, ∑ p : Overlap (Fin r) (Fin r),
      (Fintype.card W).descFactorial (Fintype.card (Fin r ⊕ Fresh p)) *
        overlapProduct score p (positions p) e := by
  classical
  rw [sum_comm]
  have expand (p : Overlap (Fin r) (Fin r)) :
      (∑ e : Fin h ↪ W,
        ((Fintype.card W).descFactorial (Fintype.card (Fin r ⊕ Fresh p)) : ℤ) *
          overlapProduct score p (positions p) e) =
          ((Fintype.card W).descFactorial h : ℤ) *
          ∑ e : (Fin r ⊕ Fresh p) ↪ W,
            score (Function.Embedding.inl.trans e) * score ((overlapRight p).trans e) := by
    unfold overlapProduct
    rw [← mul_sum, sum_restrictEmbedding (positions p)
      (fun u => score (Function.Embedding.inl.trans u) * score ((overlapRight p).trans u)),
      ← mul_assoc, ← Int.natCast_mul]
    congr 2
    rw [Fintype.card_fin, mul_comm]
    have hp : Fintype.card (Fin r ⊕ Fresh p) ≤ h := by
      simpa using Fintype.card_le_of_injective (positions p) (positions p).injective
    exact Nat.descFactorial_mul_descFactorial hp
  simp_rw [expand, ← mul_sum]
  rw [sum_samplePair]
  exact mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)

/-- Sum a finite moment row over roots of a fixed labeled type. -/
theorem sum_sampleMoment_nonneg [DecidableEq W] {k r h : ℕ}
    [Fintype (Overlap (Fin r) (Fin r))] [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin h)
    (selectRoot : (Fin k ↪ W) → Prop) [DecidablePred selectRoot]
    (score : (root : Fin k ↪ W) → (Fin r ↪ ↥(Set.range root)ᶜ) → ℤ) :
    0 ≤ ∑ e : Fin (k + h) ↪ W,
      let root := (splitSample k h W e).1
      let outer := (splitSample k h W e).2
      if selectRoot root then
        ∑ p : Overlap (Fin r) (Fin r),
          ((Fintype.card W - k).descFactorial (Fintype.card (Fin r ⊕ Fresh p)) : ℤ) *
            overlapProduct (score root) p (positions p) outer
      else 0 := by
  classical
  let term (p : Σ root : Fin k ↪ W, Fin h ↪ ↥(Set.range root)ᶜ) : ℤ :=
    if selectRoot p.1 then
      ∑ overlap : Overlap (Fin r) (Fin r),
        ((Fintype.card W - k).descFactorial (Fintype.card (Fin r ⊕ Fresh overlap)) : ℤ) *
          overlapProduct (score p.1) overlap (positions overlap) p.2
    else 0
  change 0 ≤ ∑ e, term (splitSample k h W e)
  rw [(splitSample k h W).sum_comp term, Fintype.sum_sigma]
  apply sum_nonneg
  intro root _
  by_cases hr : selectRoot root
  · have hcard : Fintype.card ↥(Set.range root)ᶜ = Fintype.card W - k := by
      rw [Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
    simpa only [term, if_pos hr, hcard] using
      sum_weightedOverlap_nonneg (W := ↥(Set.range root)ᶜ) positions (score root)
  · simp [term, hr]

end

end Erdos23Finite
