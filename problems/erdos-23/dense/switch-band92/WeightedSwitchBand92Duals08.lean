import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes40 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 0, 2, 6, 0, 1, 1, 5, 0, 6, 4, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 7, 0, 3, 0])
]

theorem checkedBoxOrder40 : checkedBoxes40.map Prod.fst = boxes63 := rfl
theorem checks40 : checkedBoxes40.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨2,11,3⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes41 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 0, 2, 6, 0, 1, 1, 5, 0, 6, 4, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 7, 0, 3, 0])
]

theorem checkedBoxOrder41 : checkedBoxes41.map Prod.fst = boxes63 := rfl
theorem checks41 : checkedBoxes41.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨3,9,4⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes42 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 0, 2, 6, 0, 1, 1, 5, 0, 6, 4, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 1, 2, 6, 0, 1, 0, 4, 8, 0, 4, 0])
]

theorem checkedBoxOrder42 : checkedBoxes42.map Prod.fst = boxes63 := rfl
theorem checks42 : checkedBoxes42.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨4,7,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes43 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder43 : checkedBoxes43.map Prod.fst = boxes63 := rfl
theorem checks43 : checkedBoxes43.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨5,5,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes44 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder44 : checkedBoxes44.map Prod.fst = boxes63 := rfl
theorem checks44 : checkedBoxes44.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨6,3,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
