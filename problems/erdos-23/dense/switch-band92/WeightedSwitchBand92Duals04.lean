import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes20 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 18, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0])
]

theorem checkedBoxOrder20 : checkedBoxes20.map Prod.fst = boxes60 := rfl
theorem checks20 : checkedBoxes20.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨4,4,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes21 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 10, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0])
]

theorem checkedBoxOrder21 : checkedBoxes21.map Prod.fst = boxes60 := rfl
theorem checks21 : checkedBoxes21.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨5,2,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes22 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 0, 10, 0, 8]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [0, 5, 0, 8, 0, 1, 0, 6, 10, 0, 0, 8]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0])
]

theorem checkedBoxOrder22 : checkedBoxes22.map Prod.fst = boxes60 := rfl
theorem checks22 : checkedBoxes22.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨6,0,10⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes23 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [1, 0, 3, 5, 0, 1, 0, 2, 10, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [6, 0, 3, 5, 0, 1, 0, 0, 4, 0, 8, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0])
]

theorem checkedBoxOrder23 : checkedBoxes23.map Prod.fst = boxes61 := rfl
theorem checks23 : checkedBoxes23.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨0,13,3⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes24 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 3, 2, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 8, 0, 12, 0]),
  (boxLiteral [6, 6, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 1, 1, 1, 1, 0], .plain [0, 1, 2, 6, 0, 1, 0, 4, 10, 0, 0, 2]),
  (boxLiteral [16, 3, 2, 1, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0]),
  (boxLiteral [16, 5, 2, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0])
]

theorem checkedBoxOrder24 : checkedBoxes24.map Prod.fst = boxes61 := rfl
theorem checks24 : checkedBoxes24.all 
    (fun a => a.2.checkWithBudget (528-7*61) (⟨61,⟨1,11,4⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
