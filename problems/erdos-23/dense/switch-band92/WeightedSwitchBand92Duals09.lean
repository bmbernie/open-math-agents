import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes45 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder45 : checkedBoxes45.map Prod.fst = boxes63 := rfl
theorem checks45 : checkedBoxes45.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨7,1,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes46 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder46 : checkedBoxes46.map Prod.fst = boxes64 := rfl
theorem checks46 : checkedBoxes46.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨0,16,0⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes47 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder47 : checkedBoxes47.map Prod.fst = boxes64 := rfl
theorem checks47 : checkedBoxes47.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨1,14,1⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes48 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 7, 0, 3, 0])
]

theorem checkedBoxOrder48 : checkedBoxes48.map Prod.fst = boxes64 := rfl
theorem checks48 : checkedBoxes48.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨2,12,2⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes49 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 7, 0, 3, 0])
]

theorem checkedBoxOrder49 : checkedBoxes49.map Prod.fst = boxes64 := rfl
theorem checks49 : checkedBoxes49.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨3,10,3⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
