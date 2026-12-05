import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items156 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,1,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,1,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes156 : items156.map Prod.fst = boxes64 := rfl
theorem checkedItems156 : items156.all (fun x => x.2.check (⟨64,⟨1,0,15,0⟩⟩ : Mode) x.1) = true := by decide +kernel
def items157 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,1,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes157 : items157.map Prod.fst = boxes64 := rfl
theorem checkedItems157 : items157.all (fun x => x.2.check (⟨64,⟨1,1,13,1⟩⟩ : Mode) x.1) = true := by decide +kernel
def items158 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,1,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes158 : items158.map Prod.fst = boxes64 := rfl
theorem checkedItems158 : items158.all (fun x => x.2.check (⟨64,⟨1,2,11,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items159 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes159 : items159.map Prod.fst = boxes64 := rfl
theorem checkedItems159 : items159.all (fun x => x.2.check (⟨64,⟨1,3,9,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items160 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes160 : items160.map Prod.fst = boxes64 := rfl
theorem checkedItems160 : items160.all (fun x => x.2.check (⟨64,⟨1,4,7,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items161 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes161 : items161.map Prod.fst = boxes64 := rfl
theorem checkedItems161 : items161.all (fun x => x.2.check (⟨64,⟨1,5,5,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items162 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [3,0,1,2,6,0,1,12,0,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [3,0,1,2,6,0,1,16,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [3,0,1,2,6,0,1,12,0,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes162 : items162.map Prod.fst = boxes64 := rfl
theorem checkedItems162 : items162.all (fun x => x.2.check (⟨64,⟨1,6,3,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items163 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,24,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,16,0,0,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,6,0,0,3,15,0,0])
]
theorem itemBoxes163 : items163.map Prod.fst = boxes64 := rfl
theorem checkedItems163 : items163.all (fun x => x.2.check (⟨64,⟨1,7,1,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items164 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,1,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,1,0,3,5,0,1,9,0,0,0,0,3,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes164 : items164.map Prod.fst = boxes64 := rfl
theorem checkedItems164 : items164.all (fun x => x.2.check (⟨64,⟨2,0,12,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items165 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes165 : items165.map Prod.fst = boxes64 := rfl
theorem checkedItems165 : items165.all (fun x => x.2.check (⟨64,⟨2,1,10,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items166 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,2,0,0,4,6,0,0])
]
theorem itemBoxes166 : items166.map Prod.fst = boxes64 := rfl
theorem checkedItems166 : items166.all (fun x => x.2.check (⟨64,⟨2,2,8,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items167 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,21,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,15,1,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,11,1,0,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,4,0,0,3,9,0,0])
]
theorem itemBoxes167 : items167.map Prod.fst = boxes64 := rfl
theorem checkedItems167 : items167.all (fun x => x.2.check (⟨64,⟨2,3,6,5⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
