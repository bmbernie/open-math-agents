import FiniteHostFlags
import Mathlib.Data.Finset.Sort

/-! Computable overlap types and positions for a rooted moment score. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

private def injectiveSome {r : ℕ} (f : Fin r → Option (Fin r)) : Prop :=
  ∀ i j x, f i = some x → f j = some x → i = j

private instance {r : ℕ} (f : Fin r → Option (Fin r)) : Decidable (injectiveSome f) :=
  inferInstanceAs (Decidable (∀ i j x, f i = some x → f j = some x → i = j))

/-- Expose finite overlap enumeration without choosing unspecified instances. -/
@[instance_reducible]
def overlapFintype (r : ℕ) : Fintype (Overlap (Fin r) (Fin r)) :=
  Fintype.subtype (univ.filter injectiveSome) (fun _ => by simp [injectiveSome])

def freshIndices {r : ℕ} (p : Overlap (Fin r) (Fin r)) : Finset (Fin r) :=
  univ.filter (fun i => p.1 i = none)

@[instance_reducible]
def freshFintype {r : ℕ} (p : Overlap (Fin r) (Fin r)) : Fintype (Fresh p) :=
  Fintype.subtype (freshIndices p) (fun _ => by simp [freshIndices])

private def freshRank {r : ℕ} (p : Overlap (Fin r) (Fin r)) :
    Fresh p ≃ Fin (freshIndices p).card :=
  (Equiv.subtypeEquivProp (by funext i; simp [freshIndices])).trans
    ((freshIndices p).orderIsoOfFin rfl).symm.toEquiv

/-- The first sample occupies the initial slots. Fresh positions of the
second sample follow in their original order. -/
def overlapPositions {r h : ℕ} (room : 2 * r ≤ h)
    (p : Overlap (Fin r) (Fin r)) : (Fin r ⊕ Fresh p) ↪ Fin h :=
  ((Equiv.sumCongr (Equiv.refl _) (freshRank p)).trans finSumFinEquiv).toEmbedding.trans
    (Fin.castLEEmb (by
      have used : (freshIndices p).card ≤ r := by
        exact (Finset.card_le_card (Finset.filter_subset _ _)).trans_eq
          (by simp : (univ : Finset (Fin r)).card = r)
      omega))

/-- Fully computable row for a squared rooted flag score. -/
def conditionedMomentExec {k r h : ℕ} (n : ℕ) (room : 2 * r ≤ h)
    (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) (H : AdjMatrix (k + h)) : ℤ :=
  letI := overlapFintype r
  letI : ∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p) := freshFintype
  conditionedMoment n pattern (overlapPositions room) flagScore H

theorem sum_conditionedMomentExec_nonneg {n k r h : ℕ} (A : AdjMatrix n)
    (room : 2 * r ≤ h) (pattern : AdjMatrix k → Prop) [DecidablePred pattern]
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    0 ≤ ∑ e : Fin (k + h) ↪ Fin n,
      conditionedMomentExec n room pattern flagScore (sample A e) := by
  let _ := overlapFintype r
  let _ : ∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p) := freshFintype
  exact sum_conditionedMoment_nonneg A pattern (overlapPositions room) flagScore

end Erdos23Enumeration
