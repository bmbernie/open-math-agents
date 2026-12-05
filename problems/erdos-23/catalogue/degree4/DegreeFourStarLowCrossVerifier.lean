import DegreeFourStarLowCrossData

namespace DegreeFourStarLowCross

open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

def checkWindow (start length : ℕ) : Bool :=
  (List.range' start length).all fun i =>
    let word := degreeFourStars9.word i
    if starExcess (matrix 9 word) 0 ≤ 2 then decide (score word < 0) else true

theorem window_sound {start length i : ℕ} (h : checkWindow start length = true)
    (hi : start ≤ i ∧ i < start + length)
    (hs : starExcess (matrix 9 (degreeFourStars9.word i)) 0 ≤ 2) :
    score (degreeFourStars9.word i) < 0 := by
  have hmem : i ∈ List.range' start length := List.mem_range'.mpr ⟨i - start, by omega, by omega⟩
  have entry := List.all_eq_true.mp h i hmem
  dsimp only at entry
  rw [if_pos hs] at entry
  exact of_decide_eq_true entry

end DegreeFourStarLowCross
