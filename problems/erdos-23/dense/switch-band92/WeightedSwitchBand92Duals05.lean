import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes25 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 10, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder25 : checkedBoxes25.map Prod.fst = boxes61 := rfl
theorem checks25 : checkedBoxes25.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨2,9,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes26 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder26 : checkedBoxes26.map Prod.fst = boxes61 := rfl
theorem checks26 : checkedBoxes26.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨3,7,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes27 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder27 : checkedBoxes27.map Prod.fst = boxes61 := rfl
theorem checks27 : checkedBoxes27.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨4,5,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes28 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0])
]

theorem checkedBoxOrder28 : checkedBoxes28.map Prod.fst = boxes61 := rfl
theorem checks28 : checkedBoxes28.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨5,3,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes29 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0])
]

theorem checkedBoxOrder29 : checkedBoxes29.map Prod.fst = boxes61 := rfl
theorem checks29 : checkedBoxes29.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨6,1,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
