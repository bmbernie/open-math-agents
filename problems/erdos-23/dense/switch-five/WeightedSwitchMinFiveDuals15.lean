import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items180 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes180 : items180.map Prod.fst = boxes64 := rfl
theorem checkedItems180 : items180.all (fun x => x.2.check (⟨64,⟨5,0,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items181 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes181 : items181.map Prod.fst = boxes64 := rfl
theorem checkedItems181 : items181.all (fun x => x.2.check (⟨64,⟨5,1,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items182 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [0,0,0,0,8,0,1,11,5,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes182 : items182.map Prod.fst = boxes64 := rfl
theorem checkedItems182 : items182.all (fun x => x.2.check (⟨64,⟨6,0,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
