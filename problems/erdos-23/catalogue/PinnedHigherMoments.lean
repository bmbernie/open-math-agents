import PinnedGraphRows

/-! Pinned Gram rows with three or four free vertices in each flag. -/

namespace Erdos23Enumeration

open Erdos23Finite

def PinnedGraphRow.ofMomentThree {n h lo hi delta k : ℕ} (fit : k + 6 ≤ h)
    (word : ℕ) (table : List (ℕ × ℤ)) : PinnedGraphRow n h lo hi delta where
  order := k + 6
  fits := fit
  raw := conditionedMomentExec (k := k + 1) (r := 3) (h := 6) n (by decide)
    (rootMatches word) (smallFlagWeight table)
  nonnegative A pivot _ _ _ := by
    let _ := overlapFintype 3
    let _ : ∀ p : Overlap (Fin 3) (Fin 3), Fintype (Fresh p) := freshFintype
    exact sum_conditionedMoment_selected_nonneg A (fun root : Fin (k + 1) ↪ Fin n => root 0 = pivot)
      (rootMatches word) (overlapPositions (h := 6) (r := 3) (by decide)) (smallFlagWeight table)

def PinnedGraphRow.ofMomentFour {n h lo hi delta k : ℕ} (fit : k + 8 ≤ h)
    (word : ℕ) (table : List (ℕ × ℤ)) : PinnedGraphRow n h lo hi delta where
  order := k + 8
  fits := fit
  raw := conditionedMomentExec (k := k + 1) (r := 4) (h := 8) n (by decide)
    (rootMatches word) (smallFlagWeight table)
  nonnegative A pivot _ _ _ := by
    let _ := overlapFintype 4
    let _ : ∀ p : Overlap (Fin 4) (Fin 4), Fintype (Fresh p) := freshFintype
    exact sum_conditionedMoment_selected_nonneg A (fun root : Fin (k + 1) ↪ Fin n => root 0 = pivot)
      (rootMatches word) (overlapPositions (h := 8) (r := 4) (by decide)) (smallFlagWeight table)

end Erdos23Enumeration
