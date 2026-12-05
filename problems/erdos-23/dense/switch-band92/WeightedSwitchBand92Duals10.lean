import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes50 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 7, 0, 3, 0])
]

theorem checkedBoxOrder50 : checkedBoxes50.map Prod.fst = boxes64 := rfl
theorem checks50 : checkedBoxes50.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨4,8,4⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes51 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 1, 2, 6, 0, 1, 0, 4, 8, 0, 4, 0])
]

theorem checkedBoxOrder51 : checkedBoxes51.map Prod.fst = boxes64 := rfl
theorem checks51 : checkedBoxes51.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨5,6,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes52 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder52 : checkedBoxes52.map Prod.fst = boxes64 := rfl
theorem checks52 : checkedBoxes52.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨6,4,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes53 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder53 : checkedBoxes53.map Prod.fst = boxes64 := rfl
theorem checks53 : checkedBoxes53.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨7,2,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes54 : List (GainBox × BoxDual) := [
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder54 : checkedBoxes54.map Prod.fst = boxes64 := rfl
theorem checks54 : checkedBoxes54.all 
    (fun a => a.2.checkWithBudget (528-7*64) (⟨64,⟨8,0,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
