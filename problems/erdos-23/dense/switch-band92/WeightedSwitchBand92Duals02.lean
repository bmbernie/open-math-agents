import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes10 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 7, 0, 2, 12, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 8, 0, 9, 3]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 11, 0, 3]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 6, 2, 12, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 11, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 8, 2]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [13, 1, 5, 11, 0, 2, 0, 9, 0, 0, 19, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder10 : checkedBoxes10.map Prod.fst = boxes59 := rfl
theorem checks10 : checkedBoxes10.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨0,11,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes11 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 7, 0, 2, 12, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 7, 3]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 11, 0, 3]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 6, 2, 12, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 4, 6]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder11 : checkedBoxes11.map Prod.fst = boxes59 := rfl
theorem checks11 : checkedBoxes11.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨1,9,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes12 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 14, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 20, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 7, 0, 6, 8, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 7, 3]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder12 : checkedBoxes12.map Prod.fst = boxes59 := rfl
theorem checks12 : checkedBoxes12.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨2,7,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes13 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 14, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 20, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 7, 3]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0])
]

theorem checkedBoxOrder13 : checkedBoxes13.map Prod.fst = boxes59 := rfl
theorem checks13 : checkedBoxes13.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨3,5,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes14 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 14, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 20, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0])
]

theorem checkedBoxOrder14 : checkedBoxes14.map Prod.fst = boxes59 := rfl
theorem checks14 : checkedBoxes14.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨4,3,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
