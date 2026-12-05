import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items24 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,5,3]),
(boxLiteral [8,5,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,2,6]),
(boxLiteral [8,6,3,2,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes24 : items24.map Prod.fst = boxes58 := rfl
theorem checkedItems24 : items24.all (fun x => x.2.check (⟨58,⟨0,4,4,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items25 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [7,5,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [8,4,4,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [8,5,3,1,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [8,6,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [8,8,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,6,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,8,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes25 : items25.map Prod.fst = boxes58 := rfl
theorem checkedItems25 : items25.all (fun x => x.2.check (⟨58,⟨0,5,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items26 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [7,5,2,1,1,1],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [8,4,4,2,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [5,0,5,0,8,0,1,0,0,6,3,7,0,8]),
(boxLiteral [8,5,3,1,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [8,6,3,2,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,8,4,0,0,0],.plain [10,2,6,0,8,0,1,0,4,0,0,20,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [16,3,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,0,5,0,8,0,1,0,0,6,3,7,0,8]),
(boxLiteral [16,6,2,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,8,2,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,20,0,0])
]
theorem itemBoxes26 : items26.map Prod.fst = boxes58 := rfl
theorem checkedItems26 : items26.all (fun x => x.2.check (⟨58,⟨0,6,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items27 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,9,3]),
(boxLiteral [8,5,3,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [7,11,3,3,13,0,2,0,0,2,13,0,21,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,4,3,0,8,0,1,0,0,7,0,5,12,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,6,1,2,6,0,1,0,0,0,5,1,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [4,6,1,2,6,0,1,0,0,0,6,0,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes27 : items27.map Prod.fst = boxes58 := rfl
theorem checkedItems27 : items27.all (fun x => x.2.check (⟨58,⟨1,0,9,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items28 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,10,0,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes28 : items28.map Prod.fst = boxes58 := rfl
theorem checkedItems28 : items28.all (fun x => x.2.check (⟨58,⟨1,1,7,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items29 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,5,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes29 : items29.map Prod.fst = boxes58 := rfl
theorem checkedItems29 : items29.all (fun x => x.2.check (⟨58,⟨1,2,5,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items30 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,2,6]),
(boxLiteral [8,6,3,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes30 : items30.map Prod.fst = boxes58 := rfl
theorem checkedItems30 : items30.all (fun x => x.2.check (⟨58,⟨1,3,3,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items31 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,8,0,1,0,5,1,8,2,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [7,5,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [8,5,3,1,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [8,6,3,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes31 : items31.map Prod.fst = boxes58 := rfl
theorem checkedItems31 : items31.all (fun x => x.2.check (⟨58,⟨1,4,1,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items32 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [2,4,0,0,8,0,1,0,3,9,0,0,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,9,3]),
(boxLiteral [8,5,3,1,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,4,3,0,8,0,1,0,0,7,0,5,12,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [3,5,1,2,6,0,1,0,0,0,7,0,9,0]),
(boxLiteral [16,8,2,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes32 : items32.map Prod.fst = boxes58 := rfl
theorem checkedItems32 : items32.all (fun x => x.2.check (⟨58,⟨2,0,6,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items33 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [2,4,0,0,8,0,1,0,3,9,0,0,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes33 : items33.map Prod.fst = boxes58 := rfl
theorem checkedItems33 : items33.all (fun x => x.2.check (⟨58,⟨2,1,4,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items34 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [8,6,3,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes34 : items34.map Prod.fst = boxes58 := rfl
theorem checkedItems34 : items34.all (fun x => x.2.check (⟨58,⟨2,2,2,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items35 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,1,0,0,8,0,1,0,5,0,10,0,9,0]),
(boxLiteral [7,4,4,1,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [7,5,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [5,2,7,0,8,0,1,0,0,4,10,0,0,10]),
(boxLiteral [8,5,3,1,1,0],.plain [5,0,5,0,8,0,1,0,0,6,3,7,0,8]),
(boxLiteral [8,6,3,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [10,2,6,0,8,0,1,0,4,0,0,20,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,5,0,8,0,1,0,0,9,0,7,0,8]),
(boxLiteral [16,3,3,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,7,0,8,0,1,0,0,4,5,5,0,10]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes35 : items35.map Prod.fst = boxes58 := rfl
theorem checkedItems35 : items35.all (fun x => x.2.check (⟨58,⟨2,3,0,11⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
