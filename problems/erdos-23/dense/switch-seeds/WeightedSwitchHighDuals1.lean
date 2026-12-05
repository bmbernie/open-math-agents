import WeightedSwitchHighNumeric
namespace WeightedSwitchHigh
open Erdos23SwitchSat
set_option maxRecDepth 90000
set_option maxHeartbeats 0
def items8 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [2,0,0,8,0,1,3,1,10,0,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,8,0,1,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,8,0,1,3,3,4,14,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,4,4,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,5,2,2,0,0],.plain [0,3,0,8,0,1,0,6,10,0,8,0]),
(boxLiteral [16,5,3,1,1,0],.plain [0,3,0,8,0,1,0,6,1,11,0,6]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [2,3,0,8,0,1,0,4,3,7,10,0])
]
theorem itemBoxes8 : items8.map Prod.fst = boxes59 := rfl
theorem checkedItems8 : items8.all (fun x => x.2.check (⟨59,⟨5,3,8⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
def items9 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,8,0,1,3,3,10,0,8,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [7,5,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,8,0,1,3,3,18,0,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,0,0,8,0,1,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [0,3,0,8,0,1,0,6,1,17,0,0]),
(boxLiteral [16,4,4,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,5,2,2,0,0],.plain [0,3,0,8,0,1,0,6,10,0,8,0]),
(boxLiteral [16,5,3,1,1,0],.plain [0,4,0,8,0,1,0,6,0,11,0,7]),
(boxLiteral [16,5,5,0,0,0],.plain [0,4,0,8,0,1,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [0,3,0,8,0,1,0,6,12,0,0,6]),
(boxLiteral [16,7,1,0,0,0],.plain [0,3,0,8,0,1,0,6,1,9,8,0])
]
theorem itemBoxes9 : items9.map Prod.fst = boxes59 := rfl
theorem checkedItems9 : items9.all (fun x => x.2.check (⟨59,⟨6,1,9⟩⟩ : SwitchMode) x.1) = true := by decide +kernel
end WeightedSwitchHigh
