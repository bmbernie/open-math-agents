import WeightedSwitchAllNumeric
namespace WeightedSwitchAll
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def items8 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,4,4,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [7,5,5,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [7,7,4,1,1,0],.plain [0,0,0,8,0,1,6,0,4,11,0,3]),
(boxLiteral [8,5,3,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,3,3,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,4,0,0],.plain [4,3,0,8,0,1,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,5,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,8,2,2,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes8 : items8.map Prod.fst = boxes57 := rfl
theorem checkedItems8 : items8.all (fun x => x.2.check (⟨57,⟨3,5,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items9 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [7,4,4,2,2,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [7,5,5,1,1,1],.plain [0,4,0,8,0,1,0,6,0,18,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [7,7,4,1,1,0],.plain [0,4,0,8,0,1,6,0,0,11,0,7]),
(boxLiteral [8,5,3,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,3,3,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,4,0,0],.plain [0,3,0,8,0,1,0,16,0,0,8,0]),
(boxLiteral [16,5,3,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,5,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,8,2,2,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes9 : items9.map Prod.fst = boxes57 := rfl
theorem checkedItems9 : items9.all (fun x => x.2.check (⟨57,⟨4,3,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items10 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [7,4,4,2,2,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [7,5,5,1,1,1],.plain [0,4,0,8,0,1,0,6,0,18,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [7,7,4,1,1,0],.plain [2,6,0,8,0,1,4,0,0,11,0,9]),
(boxLiteral [8,5,3,2,2,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,3,3,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,4,0,0],.plain [0,1,0,1,0,0,0,2,0,0,1,0]),
(boxLiteral [16,5,3,1,1,1],.plain [0,4,0,8,0,1,0,6,0,18,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [16,5,5,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [2,6,0,8,0,1,0,4,0,11,0,9]),
(boxLiteral [16,8,2,2,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes10 : items10.map Prod.fst = boxes57 := rfl
theorem checkedItems10 : items10.all (fun x => x.2.check (⟨57,⟨5,1,10⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items11 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,1,0,0,1,0,2,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [16,3,2,2,1,1],.plain [6,0,3,5,0,1,0,0,4,0,8,0]),
(boxLiteral [16,3,3,2,1,0],.plain [13,1,5,11,0,2,0,0,9,0,17,2]),
(boxLiteral [16,4,4,2,0,0],.plain [13,1,5,11,0,2,0,9,0,0,19,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [4,1,2,6,0,1,0,0,14,0,0,2]),
(boxLiteral [16,6,3,2,0,0],.plain [13,1,5,11,0,2,0,0,9,0,19,0]),
(boxLiteral [16,8,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes11 : items11.map Prod.fst = boxes58 := rfl
theorem checkedItems11 : items11.all (fun x => x.2.check (⟨58,⟨0,12,4⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items12 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,1,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,1,0,0,1,0,2,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [2,0,0,8,0,1,3,1,6,4,7,3]),
(boxLiteral [16,3,2,2,1,1],.plain [4,1,2,6,0,1,0,0,8,0,6,2]),
(boxLiteral [16,3,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,2,0,0],.plain [4,3,0,8,0,1,0,7,0,5,12,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [4,1,2,6,0,1,0,0,14,0,0,2]),
(boxLiteral [16,6,3,2,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,8,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes12 : items12.map Prod.fst = boxes58 := rfl
theorem checkedItems12 : items12.all (fun x => x.2.check (⟨58,⟨1,10,5⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items13 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,1,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [2,0,0,8,0,1,3,1,6,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,1,0,0,1,0,2,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [2,0,0,8,0,1,3,1,6,4,7,3]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,3,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [4,1,2,6,0,1,0,0,14,0,0,2]),
(boxLiteral [16,6,3,2,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,8,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes13 : items13.map Prod.fst = boxes58 := rfl
theorem checkedItems13 : items13.all (fun x => x.2.check (⟨58,⟨2,8,6⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items14 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,1,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,3,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes14 : items14.map Prod.fst = boxes58 := rfl
theorem checkedItems14 : items14.all (fun x => x.2.check (⟨58,⟨3,6,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items15 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,8,0,1,3,3,10,0,5,3]),
(boxLiteral [7,4,4,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,3,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,8,4,0,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0])
]
theorem itemBoxes15 : items15.map Prod.fst = boxes58 := rfl
theorem checkedItems15 : items15.all (fun x => x.2.check (⟨58,⟨4,4,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
end WeightedSwitchAll
