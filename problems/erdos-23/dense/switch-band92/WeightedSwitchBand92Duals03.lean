import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes15 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 4, 4, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [7, 5, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [7, 6, 1, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 18, 0, 0, 0]),
  (boxLiteral [8, 4, 4, 2, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [8, 5, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [8, 5, 3, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [8, 6, 3, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 17, 0, 0]),
  (boxLiteral [16, 3, 2, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 2, 6]),
  (boxLiteral [16, 3, 3, 1, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 11, 0, 7]),
  (boxLiteral [16, 3, 3, 2, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [16, 4, 4, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 5, 3, 1, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 5, 5, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 6, 2, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 8, 2, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0])
]

theorem checkedBoxOrder15 : checkedBoxes15.map Prod.fst = boxes59 := rfl
theorem checks15 : checkedBoxes15.all 
    (fun a => a.2.checkWithBudget (528-7*59) (⟨59,⟨5,1,10⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes16 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 2, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 7, 0, 2, 12, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 6, 2, 12, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [3, 0, 3, 5, 0, 1, 0, 0, 12, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 8, 0, 0]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 12, 0, 0, 0]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [6, 0, 3, 5, 0, 1, 0, 0, 4, 0, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [6, 0, 3, 5, 0, 1, 0, 0, 4, 0, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 4, 3, 5, 0])
]

theorem checkedBoxOrder16 : checkedBoxes16.map Prod.fst = boxes60 := rfl
theorem checks16 : checkedBoxes16.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨0,12,4⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes17 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 20, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 7, 0, 6, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 7, 0, 6, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 16, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder17 : checkedBoxes17.map Prod.fst = boxes60 := rfl
theorem checks17 : checkedBoxes17.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨1,10,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes18 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 10, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [2, 0, 0, 8, 0, 1, 3, 1, 20, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 11, 0, 3]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 7, 0, 6, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 7, 0, 6, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder18 : checkedBoxes18.map Prod.fst = boxes60 := rfl
theorem checks18 : checkedBoxes18.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨2,8,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes19 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 2, 2, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [6, 6, 3, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [6, 6, 4, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 1, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 18, 0, 0, 0]),
  (boxLiteral [8, 3, 3, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [8, 4, 4, 1, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [8, 5, 3, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [8, 5, 5, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 7, 0, 9, 8, 0]),
  (boxLiteral [8, 8, 1, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 1, 1, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 18, 0, 0, 0]),
  (boxLiteral [16, 3, 2, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 1, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 5, 2, 1, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 6, 1, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0]),
  (boxLiteral [16, 7, 1, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder19 : checkedBoxes19.map Prod.fst = boxes60 := rfl
theorem checks19 : checkedBoxes19.all 
    (fun a => a.2.checkWithBudget (528-7*60) (⟨60,⟨3,6,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
