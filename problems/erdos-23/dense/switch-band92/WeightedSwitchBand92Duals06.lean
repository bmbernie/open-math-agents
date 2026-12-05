import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes30 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [5, 0, 1, 7, 0, 1, 2, 0, 7, 0, 11, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [5, 0, 1, 7, 0, 1, 2, 0, 6, 1, 11, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [3, 0, 1, 7, 0, 1, 2, 0, 6, 3, 9, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder30 : checkedBoxes30.map Prod.fst = boxes62 := rfl
theorem checks30 : checkedBoxes30.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨0,14,2⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes31 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [4, 0, 0, 8, 0, 1, 3, 1, 8, 0, 12, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder31 : checkedBoxes31.map Prod.fst = boxes62 := rfl
theorem checks31 : checkedBoxes31.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨1,12,3⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes32 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 10, 0, 10, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder32 : checkedBoxes32.map Prod.fst = boxes62 := rfl
theorem checks32 : checkedBoxes32.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨2,10,4⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes33 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [3, 0, 3, 5, 0, 1, 0, 0, 7, 0, 5, 0])
]

theorem checkedBoxOrder33 : checkedBoxes33.map Prod.fst = boxes62 := rfl
theorem checks33 : checkedBoxes33.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨3,8,5⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes34 : List (GainBox × BoxDual) := [
  (boxLiteral [5, 5, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [6, 3, 2, 2, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 10, 0, 8, 0]),
  (boxLiteral [7, 3, 2, 1, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [7, 4, 2, 0, 0, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 8, 0]),
  (boxLiteral [16, 4, 0, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 10, 0, 8, 0])
]

theorem checkedBoxOrder34 : checkedBoxes34.map Prod.fst = boxes62 := rfl
theorem checks34 : checkedBoxes34.all 
    (fun a => a.2.checkWithBudget (528-7*62) (⟨62,⟨4,6,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
