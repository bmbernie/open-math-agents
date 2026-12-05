import WeightedSwitchMinFiveLinear
import WeightedSwitchBoxes

/-! Apply the exact profile duals and the checked weighted switch seeds. -/
namespace Erdos23SwitchSat.MinFive

open Finset
open scoped Classical

def boxRows (mode : Mode) (box : GainBox) : List LinearRow :=
  baseRows mode ++ (List.finRange 6).map (fun i => countRow (i.val+1) (box i))

def splitLow : LinearRow := ⟨fun i => if i=13 then 1 else 0,3⟩
def splitHigh : LinearRow := ⟨fun i => if i=13 then -1 else 0,-4⟩

inductive BoxDual where
  | plain (weights : List ℕ)
  | split (lower higher : List ℕ)

def BoxDual.check (mode : Mode) (box : GainBox) : BoxDual → Bool
  | .plain weights => checkCombination (boxRows mode box) weights
  | .split lower higher =>
    checkCombination (boxRows mode box ++ [splitLow]) lower &&
      checkCombination (boxRows mode box ++ [splitHigh]) higher

theorem BoxDual.eliminates {mode : Mode} {box : GainBox}
    (p : Fin 14 → ℤ) (nonnegative : ∀ i, 0 ≤ p i)
    (rows : ∀ row ∈ boxRows mode box, row.holds p)
    (dual : BoxDual) (checked : dual.check mode box = true) : False := by
  cases dual with
  | plain w => exact combination_eliminates _ _ checked p nonnegative rows
  | split l r =>
    simp only [BoxDual.check,Bool.and_eq_true] at checked
    have low : splitLow.eval p = p 13 := by simp [splitLow,LinearRow.eval,ite_mul]
    have high : splitHigh.eval p = -p 13 := by simp [splitHigh,LinearRow.eval,ite_mul]
    by_cases small : p 13 ≤ 3
    · apply combination_eliminates _ _ checked.1 p nonnegative
      intro row hr
      rcases List.mem_append.mp hr with here | last
      · exact rows _ here
      · obtain rfl := List.mem_singleton.mp last
        change splitLow.eval p ≤ 3
        rwa [low]
    · apply combination_eliminates _ _ checked.2 p nonnegative
      intro row hr
      rcases List.mem_append.mp hr with here | last
      · exact rows _ here
      · obtain rfl := List.mem_singleton.mp last
        change splitHigh.eval p ≤ -4
        rw [high]
        omega

end Erdos23SwitchSat.MinFive
