import Erdos23RegularEightPreparedTable

/-! Store the weighted flag vectors when direct profile scoring already aggregates repeats. -/

namespace Erdos23Enumeration

open Erdos23RegularEight

def EvaluatedRootGroup.vectorBlock {n h lo hi k r d : ℕ} (word : ℕ)
    (fit : k + 2 * r ≤ h) (bound : FlagCodeBound k r d) (rows : MomentBlockRows)
    (codes : List ℕ) (vectors : DenseMomentVectors)
    (valuesOK : vectors = prepareVectors codes rows)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ codes)
    (ranks : Array ℕ)
    (ranksOK : ∀ a : Fin d, ranks[a.val]?.getD codes.length = codes.idxOf a.val) :
    EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows fit word rows⟩
  evaluate B roots := momentBlockExec n B roots bound
    (vectorIndexedCoefficient codes vectors ranks)
  correct B roots := by
    rw [vectorIndexedCoefficient_eq codes rows vectors valuesOK covers ranks ranksOK]
    exact momentBlockExec_eq B roots fit bound rows

end Erdos23Enumeration
