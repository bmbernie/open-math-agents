import WeightedSwitchAllNumeric
namespace WeightedSwitchAll
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def items0 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,5,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,4,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,5,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,7,5,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [11,10,5,1,0,0],.plain [5,0,1,7,0,1,2,0,6,1,11,0]),
(boxLiteral [11,11,3,1,1,0],.plain [3,0,1,7,0,1,2,0,6,10,0,2]),
(boxLiteral [16,4,4,2,2,1],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,4,1,0],.plain [4,3,0,8,0,1,0,4,8,0,6,6]),
(boxLiteral [16,5,3,2,2,1],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,5,5,3,1,0],.plain [4,3,0,8,0,1,0,4,3,5,6,6]),
(boxLiteral [16,6,3,2,2,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,6,3,3,1,0],.plain [6,1,2,6,0,1,0,0,6,0,8,2]),
(boxLiteral [16,6,5,3,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,7,3,1,1,1],.plain [4,1,2,6,0,1,0,0,5,11,0,0]),
(boxLiteral [16,7,5,1,1,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,8,3,2,1,0],.plain [6,1,2,6,0,1,0,0,5,1,8,2]),
(boxLiteral [16,8,5,2,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,9,5,1,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,10,3,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,10,6,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,11,4,1,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,16,2,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,16,3,1,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,16,5,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes0 : items0.map Prod.fst = boxes56 := rfl
theorem checkedItems0 : items0.all (fun x => x.2.check (⟨56,⟨0,10,6⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items1 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,5,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,4,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,5,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,7,5,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [11,10,5,1,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [11,11,3,1,1,0],.plain [3,0,1,7,0,1,2,0,6,10,0,2]),
(boxLiteral [16,4,4,2,2,1],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,4,1,0],.plain [4,3,0,8,0,1,0,4,8,0,6,6]),
(boxLiteral [16,5,3,2,2,1],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,5,5,3,1,0],.plain [4,3,0,8,0,1,0,4,3,5,6,6]),
(boxLiteral [16,6,3,2,2,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,6,3,3,1,0],.plain [4,3,0,8,0,1,0,4,8,0,6,6]),
(boxLiteral [16,6,5,3,0,0],.plain [4,3,0,8,0,1,0,4,3,5,12,0]),
(boxLiteral [16,7,3,1,1,1],.plain [2,3,0,8,0,1,0,4,3,17,0,0]),
(boxLiteral [16,7,5,1,1,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,8,3,2,1,0],.plain [4,1,2,6,0,1,0,0,5,3,6,2]),
(boxLiteral [16,8,5,2,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,9,5,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,3,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,10,6,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,11,4,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,2,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,16,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,5,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes1 : items1.map Prod.fst = boxes56 := rfl
theorem checkedItems1 : items1.all (fun x => x.2.check (⟨56,⟨1,8,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items2 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,5,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,4,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,5,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,7,5,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [11,10,5,1,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [11,11,3,1,1,0],.plain [2,0,0,8,0,1,4,0,6,11,0,3]),
(boxLiteral [16,4,4,2,2,1],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,4,1,0],.plain [4,3,0,8,0,1,0,4,8,0,6,6]),
(boxLiteral [16,5,3,2,2,1],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,3,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,6,3,2,2,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,6,3,3,1,0],.plain [2,3,0,8,0,1,0,4,10,0,4,6]),
(boxLiteral [16,6,5,3,0,0],.plain [4,3,0,8,0,1,0,4,3,5,12,0]),
(boxLiteral [16,7,3,1,1,1],.plain [2,3,0,8,0,1,0,4,3,17,0,0]),
(boxLiteral [16,7,5,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,8,3,2,1,0],.plain [2,3,0,8,0,1,0,4,3,7,4,6]),
(boxLiteral [16,8,5,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,9,5,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,10,6,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,11,4,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,2,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,16,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,5,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes2 : items2.map Prod.fst = boxes56 := rfl
theorem checkedItems2 : items2.all (fun x => x.2.check (⟨56,⟨2,6,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items3 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,5,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,5,5,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [7,6,4,3,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,5,1,1,1],.plain [0,0,0,8,0,1,6,0,4,14,0,0]),
(boxLiteral [7,7,5,2,1,0],.plain [0,0,0,8,0,1,6,0,4,6,5,3]),
(boxLiteral [11,10,5,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [11,11,3,1,1,0],.plain [2,0,0,8,0,1,4,0,6,11,0,3]),
(boxLiteral [16,4,4,2,2,1],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,4,4,4,1,0],.plain [0,1,0,1,0,0,0,1,1,0,0,1]),
(boxLiteral [16,5,3,2,2,1],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,3,1,0],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,6,3,2,2,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,6,3,3,1,0],.plain [2,3,0,8,0,1,0,4,10,0,4,6]),
(boxLiteral [16,6,5,3,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,7,3,1,1,1],.plain [2,3,0,8,0,1,0,4,3,17,0,0]),
(boxLiteral [16,7,5,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,8,3,2,1,0],.plain [2,3,0,8,0,1,0,4,3,7,4,6]),
(boxLiteral [16,8,5,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,9,5,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,10,3,1,1,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,10,6,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,11,4,1,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,16,2,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,16,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,5,0,0,0],.plain [4,6,2,6,0,1,0,0,0,8,8,0])
]
theorem itemBoxes3 : items3.map Prod.fst = boxes56 := rfl
theorem checkedItems3 : items3.all (fun x => x.2.check (⟨56,⟨3,4,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items4 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,5,3,1,0],.plain [0,1,0,1,0,0,1,0,0,1,0,1]),
(boxLiteral [7,5,5,2,1,1],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [7,6,4,3,1,0],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [7,7,5,1,1,1],.plain [0,4,0,8,0,1,6,0,0,18,0,0]),
(boxLiteral [7,7,5,2,1,0],.plain [2,6,0,8,0,1,4,0,0,10,1,9]),
(boxLiteral [11,10,5,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [11,11,3,1,1,0],.plain [2,6,0,8,0,1,4,0,0,11,0,9]),
(boxLiteral [16,4,4,2,2,1],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,4,4,4,1,0],.plain [0,1,0,1,0,0,0,1,1,0,0,1]),
(boxLiteral [16,5,3,2,2,1],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,5,5,3,1,0],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,6,3,2,2,0],.plain [0,1,0,1,0,0,0,1,0,1,0,1]),
(boxLiteral [16,6,3,3,1,0],.plain [2,3,0,8,0,1,0,4,10,0,4,6]),
(boxLiteral [16,6,5,3,0,0],.plain [0,1,0,1,0,0,0,1,0,1,1,0]),
(boxLiteral [16,7,3,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,7,5,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,8,3,2,1,0],.plain [2,3,0,8,0,1,0,4,3,7,4,6]),
(boxLiteral [16,8,5,2,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,9,5,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,10,3,1,1,0],.plain [2,6,0,8,0,1,0,4,0,11,0,9]),
(boxLiteral [16,10,6,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,11,4,1,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0]),
(boxLiteral [16,16,2,1,1,0],.split [6,3,0,8,0,1,0,0,7,5,6,6,4] [2,0,4,4,0,1,0,0,2,4,3,0,4]),
(boxLiteral [16,16,3,1,0,0],.split [5,2,1,7,0,1,0,0,6,3,11,0,2] [2,1,4,4,0,1,0,0,1,5,2,0,4]),
(boxLiteral [16,16,5,0,0,0],.plain [4,6,2,6,0,1,0,0,0,8,8,0])
]
theorem itemBoxes4 : items4.map Prod.fst = boxes56 := rfl
theorem checkedItems4 : items4.all (fun x => x.2.check (⟨56,⟨4,2,10⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items5 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,5,5,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,4,1,1,0],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [8,5,3,2,2,0],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [16,3,3,2,1,1],.plain [4,3,0,8,0,1,0,4,3,5,6,6]),
(boxLiteral [16,4,4,4,0,0],.plain [13,1,5,11,0,2,0,0,9,0,19,0]),
(boxLiteral [16,5,3,1,1,1],.plain [4,1,2,6,0,1,0,0,5,11,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [6,1,2,6,0,1,0,0,5,1,8,2]),
(boxLiteral [16,5,5,2,0,0],.plain [13,1,5,11,0,2,0,9,0,0,19,0]),
(boxLiteral [16,6,3,3,0,0],.plain [13,1,5,11,0,2,0,0,9,0,19,0]),
(boxLiteral [16,6,4,2,0,0],.plain [13,1,5,11,0,2,0,0,9,0,19,0]),
(boxLiteral [16,7,1,1,1,1],.plain [4,1,2,6,0,1,0,0,16,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,8,2,2,0,0],.plain [6,1,2,6,0,1,0,0,6,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,10,3,1,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,0,0,0,0],.plain [13,0,5,35,2,5,0,0,43,0,43,0])
]
theorem itemBoxes5 : items5.map Prod.fst = boxes57 := rfl
theorem checkedItems5 : items5.all (fun x => x.2.check (⟨57,⟨0,11,5⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items6 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,5,5,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,7,4,1,1,0],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [8,5,3,2,2,0],.plain [2,0,0,8,0,1,3,1,6,4,7,3]),
(boxLiteral [16,3,3,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,4,0,0],.plain [13,1,5,11,0,2,0,9,0,0,19,0]),
(boxLiteral [16,5,3,1,1,1],.plain [2,3,0,8,0,1,0,4,3,17,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [2,3,0,8,0,1,0,4,3,7,4,6]),
(boxLiteral [16,5,5,2,0,0],.plain [4,3,0,8,0,1,0,7,0,5,12,0]),
(boxLiteral [16,6,3,3,0,0],.plain [6,1,2,6,0,1,0,0,6,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [6,1,2,6,0,1,0,0,5,1,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [4,1,2,6,0,1,0,0,16,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [4,1,2,6,0,1,0,0,5,9,0,2]),
(boxLiteral [16,8,2,2,0,0],.plain [6,1,2,6,0,1,0,0,6,0,10,0]),
(boxLiteral [16,9,4,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes6 : items6.map Prod.fst = boxes57 := rfl
theorem checkedItems6 : items6.all (fun x => x.2.check (⟨57,⟨1,9,6⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items7 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,5,2,1,1],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [7,5,5,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,5,5,2,1,0],.plain [0,0,0,8,0,1,3,3,4,6,5,3]),
(boxLiteral [7,7,4,1,1,0],.plain [2,0,0,8,0,1,4,0,6,11,0,3]),
(boxLiteral [8,5,3,2,2,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [16,3,3,2,1,1],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,4,0,0],.plain [4,3,0,8,0,1,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,5,3,2,1,0],.plain [2,3,0,8,0,1,0,4,3,7,4,6]),
(boxLiteral [16,5,5,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [6,1,2,6,0,1,0,0,6,0,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [4,1,2,6,0,1,0,0,16,0,0,0]),
(boxLiteral [16,7,3,1,1,0],.plain [2,3,0,8,0,1,0,4,3,11,0,6]),
(boxLiteral [16,8,2,2,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0]),
(boxLiteral [16,9,4,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,16,0,0,0,0],.plain [4,1,2,6,0,1,0,0,8,0,8,0])
]
theorem itemBoxes7 : items7.map Prod.fst = boxes57 := rfl
theorem checkedItems7 : items7.all (fun x => x.2.check (⟨57,⟨2,7,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
end WeightedSwitchAll
