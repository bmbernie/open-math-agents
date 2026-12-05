import WeightedSwitchBoxes

namespace Erdos23SwitchSat

def rowsForBandedBox (mixedBound : ℕ) (mode : SwitchMode) (box : GainBox) : List LinearRow :=
  baseLinearRowsWithBudget mixedBound mode ++ (List.finRange 6).map (fun i => countRow (i.val+1) (box i))

def BoxDual.checkWithBudget (mixedBound : ℕ) (mode : SwitchMode) (box : GainBox) : BoxDual → Bool
  | .plain weights => checkCombination (rowsForBandedBox mixedBound mode box) weights
  | .split low high =>
    checkCombination (rowsForBandedBox mixedBound mode box ++ [splitLow]) low &&
    checkCombination (rowsForBandedBox mixedBound mode box ++ [splitHigh]) high

theorem BoxDual.eliminatesWithBudget {mixedBound : ℕ} {mode : SwitchMode} {p : SwitchProfiles} {box : GainBox}
    (fit : ∀ row ∈ baseLinearRowsWithBudget mixedBound mode, row.holds (linearPoint mode p))
    (zero : p.six.threes = 0)
    (inside : ∀ i, profileCounts p i ≤ box i)
    (dual : BoxDual) (checked : dual.checkWithBudget mixedBound mode box = true) : False := by
  let x := linearPoint mode p
  have nonnegative := linearPoint_nonneg mode p
  have allRows : ∀ row ∈ rowsForBandedBox mixedBound mode box, row.holds x := by
    intro row hr
    rcases List.mem_append.mp hr with base | count
    · exact fit _ base
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp count
      exact countRow_holds mode p (i.val+1) (box i) (by omega) (by omega) zero (inside i)
  cases dual with
  | plain mult => exact combination_eliminates _ _ checked x nonnegative allRows
  | split low high =>
    simp only [BoxDual.checkWithBudget,Bool.and_eq_true] at checked
    have lowerEval : splitLow.eval x = x 7 := by
      simp [splitLow,LinearRow.literal,eval_eleven]
    have upperEval : splitHigh.eval x = -x 7 := by
      simp [splitHigh,LinearRow.literal,eval_eleven]
    by_cases small : x 7 ≤ 6
    · apply combination_eliminates _ _ checked.1 x nonnegative
      intro row hr
      rcases List.mem_append.mp hr with valid | last
      · exact allRows _ valid
      · obtain rfl := List.mem_singleton.mp last
        change splitLow.eval x ≤ 6
        rwa [lowerEval]
    · apply combination_eliminates _ _ checked.2 x nonnegative
      intro row hr
      rcases List.mem_append.mp hr with valid | last
      · exact allRows _ valid
      · obtain rfl := List.mem_singleton.mp last
        change splitHigh.eval x ≤ -7
        rw [upperEval]
        omega

end Erdos23SwitchSat

