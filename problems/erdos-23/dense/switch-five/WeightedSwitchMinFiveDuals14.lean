import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items168 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [3,0,1,2,6,0,1,16,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [3,0,1,2,6,0,1,12,0,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes168 : items168.map Prod.fst = boxes64 := rfl
theorem checkedItems168 : items168.all (fun x => x.2.check (⟨64,⟨2,4,4,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items169 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes169 : items169.map Prod.fst = boxes64 := rfl
theorem checkedItems169 : items169.all (fun x => x.2.check (⟨64,⟨2,5,2,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items170 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes170 : items170.map Prod.fst = boxes64 := rfl
theorem checkedItems170 : items170.all (fun x => x.2.check (⟨64,⟨2,6,0,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items171 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes171 : items171.map Prod.fst = boxes64 := rfl
theorem checkedItems171 : items171.all (fun x => x.2.check (⟨64,⟨3,0,9,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items172 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes172 : items172.map Prod.fst = boxes64 := rfl
theorem checkedItems172 : items172.all (fun x => x.2.check (⟨64,⟨3,1,7,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items173 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes173 : items173.map Prod.fst = boxes64 := rfl
theorem checkedItems173 : items173.all (fun x => x.2.check (⟨64,⟨3,2,5,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items174 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes174 : items174.map Prod.fst = boxes64 := rfl
theorem checkedItems174 : items174.all (fun x => x.2.check (⟨64,⟨3,3,3,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items175 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes175 : items175.map Prod.fst = boxes64 := rfl
theorem checkedItems175 : items175.all (fun x => x.2.check (⟨64,⟨3,4,1,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items176 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes176 : items176.map Prod.fst = boxes64 := rfl
theorem checkedItems176 : items176.all (fun x => x.2.check (⟨64,⟨4,0,6,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items177 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes177 : items177.map Prod.fst = boxes64 := rfl
theorem checkedItems177 : items177.all (fun x => x.2.check (⟨64,⟨4,1,4,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items178 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,13,3,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes178 : items178.map Prod.fst = boxes64 := rfl
theorem checkedItems178 : items178.all (fun x => x.2.check (⟨64,⟨4,2,2,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items179 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes179 : items179.map Prod.fst = boxes64 := rfl
theorem checkedItems179 : items179.all (fun x => x.2.check (⟨64,⟨4,3,0,9⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
