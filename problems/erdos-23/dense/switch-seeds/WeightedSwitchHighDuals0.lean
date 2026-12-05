import WeightedSwitchHighNumeric
namespace WeightedSwitchHigh
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def items0 : List (GainBox × BoxDual) := [
(boxLiteral [16,4,4,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,4,0,0],.plain [4,3,0,8,0,1,0,12,0,0,12,0]),
(boxLiteral [16,5,3,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,4,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,8,2,2,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes0 : items0.map Prod.fst = boxes57 := rfl
theorem checkedItems0 : items0.all (fun x => x.2.check (⟨57,⟨3,5,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items1 : List (GainBox × BoxDual) := [
(boxLiteral [16,4,4,2,2,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,4,4,4,0,0],.plain [0,3,0,8,0,1,0,16,0,0,8,0]),
(boxLiteral [16,5,3,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,4,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,8,2,2,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes1 : items1.map Prod.fst = boxes57 := rfl
theorem checkedItems1 : items1.all (fun x => x.2.check (⟨57,⟨4,3,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items2 : List (GainBox × BoxDual) := [
(boxLiteral [16,4,4,2,2,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,4,4,4,0,0],.plain [0,1,0,1,0,0,0,2,0,0,1,0]),
(boxLiteral [16,5,3,2,2,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,5,5,2,1,1],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [16,6,3,3,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,7,1,1,1,1],.plain [2,3,0,8,0,1,0,4,20,0,0,0]),
(boxLiteral [16,7,4,1,1,0],.plain [2,6,0,8,0,1,0,4,0,11,0,9]),
(boxLiteral [16,8,2,2,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes2 : items2.map Prod.fst = boxes57 := rfl
theorem checkedItems2 : items2.all (fun x => x.2.check (⟨57,⟨5,1,10⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items3 : List (GainBox × BoxDual) := [
(boxLiteral [7,5,2,2,1,1],.plain [2,0,0,8,0,1,3,1,10,0,7,3]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,4,4,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes3 : items3.map Prod.fst = boxes58 := rfl
theorem checkedItems3 : items3.all (fun x => x.2.check (⟨58,⟨3,6,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items4 : List (GainBox × BoxDual) := [
(boxLiteral [7,5,2,2,1,1],.plain [0,0,0,8,0,1,3,3,10,0,5,3]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,4,4,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,8,4,0,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0])
]
theorem itemBoxes4 : items4.map Prod.fst = boxes58 := rfl
theorem checkedItems4 : items4.all (fun x => x.2.check (⟨58,⟨4,4,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items5 : List (GainBox × BoxDual) := [
(boxLiteral [7,5,2,2,1,1],.plain [0,0,0,8,0,1,3,3,10,0,5,3]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,4,4,2,1,0],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [16,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0])
]
theorem itemBoxes5 : items5.map Prod.fst = boxes58 := rfl
theorem checkedItems5 : items5.all (fun x => x.2.check (⟨58,⟨5,2,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items6 : List (GainBox × BoxDual) := [
(boxLiteral [7,5,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [7,6,1,1,1,1],.plain [0,3,0,8,0,1,0,6,18,0,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,4,4,2,1,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,5,3,2,1,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,5,0,8,0,1,0,6,10,0,0,8]),
(boxLiteral [16,6,3,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0])
]
theorem itemBoxes6 : items6.map Prod.fst = boxes58 := rfl
theorem checkedItems6 : items6.all (fun x => x.2.check (⟨58,⟨6,0,10⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items7 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [2,0,0,8,0,1,3,1,10,0,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,4,4,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,2,2,0,0],.plain [2,3,0,8,0,1,0,4,10,0,10,0]),
(boxLiteral [16,5,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes7 : items7.map Prod.fst = boxes59 := rfl
theorem checkedItems7 : items7.all (fun x => x.2.check (⟨59,⟨4,5,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
end WeightedSwitchHigh
