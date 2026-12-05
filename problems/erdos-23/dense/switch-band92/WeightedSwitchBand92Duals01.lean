import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes5 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [2, 0, 0, 8, 0, 1, 4, 0, 6, 11, 0, 3]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 7, 3]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 17, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 10, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 12, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 16, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 10, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder5 : checkedBoxes5.map Prod.fst = boxes58 := rfl
theorem checks5 : checkedBoxes5.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨1,8,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes6 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [2, 0, 0, 8, 0, 1, 4, 0, 6, 11, 0, 3]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 8, 0, 12, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 16, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder6 : checkedBoxes6.map Prod.fst = boxes58 := rfl
theorem checks6 : checkedBoxes6.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨2,6,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes7 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 6, 0, 4, 11, 0, 3]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 20, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder7 : checkedBoxes7.map Prod.fst = boxes58 := rfl
theorem checks7 : checkedBoxes7.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨3,4,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes8 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 1, 7]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [2, 6, 0, 8, 0, 1, 4, 0, 0, 11, 0, 9]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 20, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 11, 0, 9]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder8 : checkedBoxes8.map Prod.fst = boxes58 := rfl
theorem checks8 : checkedBoxes8.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨4,2,10⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes9 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 1, 7]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 10, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [2, 7, 0, 8, 0, 1, 4, 0, 0, 10, 0, 10]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 1, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 18, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 20, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [2, 7, 0, 8, 0, 1, 0, 4, 0, 10, 0, 10]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder9 : checkedBoxes9.map Prod.fst = boxes58 := rfl
theorem checks9 : checkedBoxes9.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨5,0,11⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
