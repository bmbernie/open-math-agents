import WeightedSwitchAllNumeric
namespace WeightedSwitchAll
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def items16 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,8,0,1,3,3,10,0,5,3]),
(boxLiteral [7,4,4,2,1,0],.plain [0,4,0,8,0,1,0,6,0,10,1,7]),
(boxLiteral [7,5,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,3,3,2,1,0],.plain [0,3,0,8,0,1,0,6,1,9,2,6]),
(boxLiteral [16,4,4,2,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,6,3,2,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0])
]
theorem itemBoxes16 : items16.map Prod.fst = boxes58 := rfl
theorem checkedItems16 : items16.all (fun x => x.2.check (⟨58,⟨5,2,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items17 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [7,4,4,2,1,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [7,5,2,1,1,1],.plain [0,4,0,8,0,1,0,6,0,18,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,3,0,8,0,1,0,6,18,0,0,0]),
(boxLiteral [8,5,3,2,1,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,3,2,2,1,1],.plain [0,3,0,8,0,1,0,6,10,0,2,6]),
(boxLiteral [16,3,3,2,1,0],.plain [0,5,0,8,0,1,0,6,0,10,0,8]),
(boxLiteral [16,4,4,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,5,0,8,0,1,0,6,10,0,0,8]),
(boxLiteral [16,6,3,2,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,8,4,0,0,0],.plain [2,6,0,8,0,1,0,4,0,10,10,0])
]
theorem itemBoxes17 : items17.map Prod.fst = boxes58 := rfl
theorem checkedItems17 : items17.all (fun x => x.2.check (⟨58,⟨6,0,10⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items18 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,1,0,0,1,0,2,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [2,0,0,8,0,1,3,1,6,11,0,3]),
(boxLiteral [8,8,1,0,0,0],.plain [3,0,1,7,0,1,2,0,6,3,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [3,0,3,5,0,1,0,0,4,8,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [1,0,3,5,0,1,0,2,2,8,0,0]),
(boxLiteral [16,4,4,1,0,0],.plain [6,0,3,5,0,1,0,4,0,0,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [6,0,3,5,0,1,0,0,4,0,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [1,0,3,5,0,1,0,2,2,5,3,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,0,3,5,0,1,0,0,12,0,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,0,3,5,0,1,0,0,4,3,5,0])
]
theorem itemBoxes18 : items18.map Prod.fst = boxes59 := rfl
theorem checkedItems18 : items18.all (fun x => x.2.check (⟨59,⟨0,13,3⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items19 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,1,0,0,1,0,1,1,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,1,0,0,1,0,2,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [2,0,0,8,0,1,3,1,6,11,0,3]),
(boxLiteral [8,8,1,0,0,0],.plain [3,0,1,7,0,1,2,0,6,3,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [1,0,3,5,0,1,0,2,2,8,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,1,0,0],.plain [1,0,3,5,0,1,0,4,0,5,3,0]),
(boxLiteral [16,5,3,1,0,0],.plain [3,0,3,5,0,1,0,0,4,3,5,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,1,2,6,0,1,0,5,0,7,4,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,0,3,5,0,1,0,0,12,0,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,0,3,5,0,1,0,0,4,3,5,0])
]
theorem itemBoxes19 : items19.map Prod.fst = boxes59 := rfl
theorem checkedItems19 : items19.all (fun x => x.2.check (⟨59,⟨1,11,4⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items20 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [7,5,2,1,1,1],.plain [2,0,0,8,0,1,3,1,6,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [8,8,1,0,0,0],.plain [3,0,1,7,0,1,2,0,6,3,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,1,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [4,1,2,6,0,1,0,0,14,0,0,2]),
(boxLiteral [16,7,1,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes20 : items20.map Prod.fst = boxes59 := rfl
theorem checkedItems20 : items20.all (fun x => x.2.check (⟨59,⟨2,9,5⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items21 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,1,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [0,0,0,8,0,1,3,3,4,11,0,3]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,1,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [4,1,2,6,0,1,0,0,14,0,0,2]),
(boxLiteral [16,7,1,0,0,0],.plain [4,1,2,6,0,1,0,0,5,3,8,0])
]
theorem itemBoxes21 : items21.map Prod.fst = boxes59 := rfl
theorem checkedItems21 : items21.all (fun x => x.2.check (⟨59,⟨3,7,6⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items22 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [2,0,0,8,0,1,3,1,10,0,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,8,0,1,3,1,20,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,1,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,8,0,1,0,4,14,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes22 : items22.map Prod.fst = boxes59 := rfl
theorem checkedItems22 : items22.all (fun x => x.2.check (⟨59,⟨4,5,7⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items23 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [2,0,0,8,0,1,3,1,10,0,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,4,4,1,0,0],.plain [0,3,0,8,0,1,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes23 : items23.map Prod.fst = boxes59 := rfl
theorem checkedItems23 : items23.all (fun x => x.2.check (⟨59,⟨5,3,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items24 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,8,0,1,3,3,10,0,8,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [7,5,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [8,5,3,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,3,3,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,4,4,1,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0])
]
theorem itemBoxes24 : items24.map Prod.fst = boxes59 := rfl
theorem checkedItems24 : items24.all (fun x => x.2.check (⟨59,⟨6,1,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
end WeightedSwitchAll
