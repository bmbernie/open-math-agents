import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes35 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder35 : checkedBoxes35.map Prod.fst = boxes62 := rfl
theorem checks35 : checkedBoxes35.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨5,4,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes36 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder36 : checkedBoxes36.map Prod.fst = boxes62 := rfl
theorem checks36 : checkedBoxes36.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨6,2,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes37 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder37 : checkedBoxes37.map Prod.fst = boxes62 := rfl
theorem checks37 : checkedBoxes37.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨7,0,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes38 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [1, 0, 3, 5, 0, 1, 0, 4, 0, 5, 3, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder38 : checkedBoxes38.map Prod.fst = boxes63 := rfl
theorem checks38 : checkedBoxes38.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨0,15,1⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes39 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 2, 2, 0, 0, 0], .plain [0, 0, 2, 6, 0, 1, 1, 5, 0, 6, 4, 0]),
  (boxLiteral [16, 2, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder39 : checkedBoxes39.map Prod.fst = boxes63 := rfl
theorem checks39 : checkedBoxes39.all 
    (fun a => a.2.checkWithBudget (528-7*63) (⟨63,⟨1,13,2⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
