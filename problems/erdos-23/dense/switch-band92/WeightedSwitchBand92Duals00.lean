import WeightedSwitchBand92Numeric

namespace Erdos23SwitchSat.Band92
set_option maxRecDepth 20000
set_option maxHeartbeats 0

def checkedBoxes0 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 5, 5, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 6, 4, 3, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 6, 5, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 4, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 5, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [8, 8, 6, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 4, 4, 2, 1, 1], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 4, 4, 2, 2, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 4, 4, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 8, 0, 6, 6]),
  (boxLiteral [16, 5, 2, 2, 2, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 5, 3, 2, 1, 1], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 5, 4, 3, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 5, 5, 2, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 6, 3, 2, 2, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 6, 3, 3, 1, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 8, 2]),
  (boxLiteral [16, 6, 5, 3, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 11, 0, 0]),
  (boxLiteral [16, 7, 3, 2, 1, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 8, 2]),
  (boxLiteral [16, 7, 5, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 7, 6, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 1, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 8, 2]),
  (boxLiteral [16, 8, 3, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 9, 0, 2]),
  (boxLiteral [16, 8, 4, 2, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 8, 5, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 9, 2, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 9, 0, 2]),
  (boxLiteral [16, 16, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 16, 3, 1, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 16, 4, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder0 : checkedBoxes0.map Prod.fst = boxes57 := rfl
theorem checks0 : checkedBoxes0.all 
    (fun a => a.2.checkWithBudget (528-7*57) (⟨57,⟨0,9,7⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes1 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 5, 5, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 6, 4, 3, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 6, 5, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 4, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 5, 1, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [8, 8, 6, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 4, 4, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 2, 2, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 4, 4, 4, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 8, 0, 6, 6]),
  (boxLiteral [16, 5, 2, 2, 2, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 5, 3, 2, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 5, 4, 3, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 5, 5, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 6, 3, 2, 2, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 6, 3, 3, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 8, 0, 6, 6]),
  (boxLiteral [16, 6, 5, 3, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 12, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 17, 0, 0]),
  (boxLiteral [16, 7, 3, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 7, 5, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 7, 6, 0, 0, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 8, 0]),
  (boxLiteral [16, 8, 2, 2, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 6, 2]),
  (boxLiteral [16, 8, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 8, 4, 2, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 8, 5, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 9, 2, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 9, 0, 2]),
  (boxLiteral [16, 16, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 16, 3, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 16, 4, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder1 : checkedBoxes1.map Prod.fst = boxes57 := rfl
theorem checks1 : checkedBoxes1.all 
    (fun a => a.2.checkWithBudget (528-7*57) (⟨57,⟨1,7,8⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes2 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 5, 5, 2, 1, 1], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [7, 6, 4, 3, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 6, 5, 2, 1, 0], .plain [0, 0, 0, 8, 0, 1, 3, 3, 4, 6, 5, 3]),
  (boxLiteral [7, 7, 4, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 5, 1, 1, 1], .plain [0, 0, 0, 8, 0, 1, 6, 0, 4, 14, 0, 0]),
  (boxLiteral [8, 8, 6, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 4, 4, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 4, 4, 2, 2, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 4, 4, 4, 1, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 5, 2, 2, 2, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 14, 0, 0, 6]),
  (boxLiteral [16, 5, 3, 2, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 5, 4, 3, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 5, 5, 2, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 6, 3, 2, 2, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 6, 3, 3, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 4, 6]),
  (boxLiteral [16, 6, 5, 3, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 12, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 17, 0, 0]),
  (boxLiteral [16, 7, 3, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 7, 5, 1, 1, 0], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 11, 0, 6]),
  (boxLiteral [16, 7, 6, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 8, 2, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 4, 6]),
  (boxLiteral [16, 8, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 8, 4, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 5, 0, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 9, 2, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 16, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 16, 3, 1, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 16, 4, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0])
]

theorem checkedBoxOrder2 : checkedBoxes2.map Prod.fst = boxes57 := rfl
theorem checks2 : checkedBoxes2.all 
    (fun a => a.2.checkWithBudget (528-7*57) (⟨57,⟨2,5,9⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes3 : List (GainBox × BoxDual) := [
  (boxLiteral [7, 5, 5, 2, 1, 1], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [7, 6, 4, 3, 1, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 7, 3]),
  (boxLiteral [7, 6, 5, 2, 1, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 1, 7]),
  (boxLiteral [7, 7, 4, 2, 1, 0], .plain [2, 0, 0, 8, 0, 1, 4, 0, 6, 4, 7, 3]),
  (boxLiteral [7, 7, 5, 1, 1, 1], .plain [0, 4, 0, 8, 0, 1, 6, 0, 0, 18, 0, 0]),
  (boxLiteral [8, 8, 6, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 4, 4, 2, 1, 1], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 4, 4, 2, 2, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 4, 4, 4, 1, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 1, 0, 0, 1]),
  (boxLiteral [16, 5, 2, 2, 2, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 12, 0, 0, 6]),
  (boxLiteral [16, 5, 3, 2, 1, 1], .plain [0, 3, 0, 8, 0, 1, 0, 6, 1, 9, 2, 6]),
  (boxLiteral [16, 5, 4, 3, 1, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 5, 5, 2, 1, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 6, 3, 2, 2, 0], .plain [0, 1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 1]),
  (boxLiteral [16, 6, 3, 3, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 4, 6]),
  (boxLiteral [16, 6, 5, 3, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 1], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 17, 0, 0]),
  (boxLiteral [16, 7, 3, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 4, 6]),
  (boxLiteral [16, 7, 5, 1, 1, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 11, 0, 9]),
  (boxLiteral [16, 7, 6, 0, 0, 0], .plain [0, 4, 0, 8, 0, 1, 0, 6, 0, 10, 8, 0]),
  (boxLiteral [16, 8, 2, 2, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 10, 0, 4, 6]),
  (boxLiteral [16, 8, 3, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 8, 4, 2, 0, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 7, 10, 0]),
  (boxLiteral [16, 8, 5, 0, 0, 0], .plain [2, 6, 0, 8, 0, 1, 0, 4, 0, 10, 10, 0]),
  (boxLiteral [16, 9, 2, 1, 1, 0], .plain [2, 3, 0, 8, 0, 1, 0, 4, 3, 11, 0, 6]),
  (boxLiteral [16, 16, 1, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 14, 0, 0, 2]),
  (boxLiteral [16, 16, 3, 1, 0, 0], .split [5, 2, 1, 7, 0, 1, 0, 0, 6, 3, 11, 0, 2] [2, 0, 4, 4, 0, 1, 0, 0, 2, 4, 3, 0, 4]),
  (boxLiteral [16, 16, 4, 0, 0, 0], .plain [4, 6, 2, 6, 0, 1, 0, 0, 0, 8, 8, 0])
]

theorem checkedBoxOrder3 : checkedBoxes3.map Prod.fst = boxes57 := rfl
theorem checks3 : checkedBoxes3.all 
    (fun a => a.2.checkWithBudget (528-7*57) (⟨57,⟨3,3,10⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

def checkedBoxes4 : List (GainBox × BoxDual) := [
  (boxLiteral [4, 4, 4, 4, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 5, 3, 2, 1, 1], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [6, 6, 3, 3, 0, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 4, 4, 2, 2, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [7, 5, 5, 2, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0]),
  (boxLiteral [7, 7, 4, 1, 1, 0], .plain [0, 0, 0, 1, 0, 0, 1, 0, 1, 1, 0, 0]),
  (boxLiteral [8, 5, 3, 2, 2, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 11, 0, 3]),
  (boxLiteral [8, 8, 4, 0, 0, 0], .plain [2, 0, 0, 8, 0, 1, 3, 1, 6, 4, 10, 0]),
  (boxLiteral [16, 3, 3, 2, 1, 1], .plain [4, 3, 0, 8, 0, 1, 0, 4, 3, 5, 6, 6]),
  (boxLiteral [16, 4, 4, 3, 0, 0], .plain [13, 1, 5, 11, 0, 2, 0, 9, 0, 0, 19, 0]),
  (boxLiteral [16, 5, 3, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 11, 0, 0]),
  (boxLiteral [16, 5, 3, 2, 1, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 8, 2]),
  (boxLiteral [16, 5, 3, 3, 0, 0], .plain [13, 1, 5, 11, 0, 2, 0, 0, 9, 0, 19, 0]),
  (boxLiteral [16, 5, 5, 2, 0, 0], .plain [4, 3, 0, 8, 0, 1, 0, 7, 0, 5, 12, 0]),
  (boxLiteral [16, 6, 4, 2, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 7, 1, 1, 1, 1], .plain [4, 1, 2, 6, 0, 1, 0, 0, 16, 0, 0, 0]),
  (boxLiteral [16, 7, 3, 1, 1, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 9, 0, 2]),
  (boxLiteral [16, 7, 4, 1, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 8, 2, 2, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 6, 0, 10, 0]),
  (boxLiteral [16, 10, 2, 1, 0, 0], .plain [6, 1, 2, 6, 0, 1, 0, 0, 5, 1, 10, 0]),
  (boxLiteral [16, 10, 3, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 5, 3, 8, 0]),
  (boxLiteral [16, 16, 0, 0, 0, 0], .plain [4, 1, 2, 6, 0, 1, 0, 0, 8, 0, 8, 0])
]

theorem checkedBoxOrder4 : checkedBoxes4.map Prod.fst = boxes58 := rfl
theorem checks4 : checkedBoxes4.all 
    (fun a => a.2.checkWithBudget (528-7*58) (⟨58,⟨0,10,6⟩⟩ : SwitchMode) a.1) = true := by decide +kernel

end Erdos23SwitchSat.Band92
