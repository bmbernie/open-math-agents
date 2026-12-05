import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items132 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,3,0,1,7,0,1,18,2,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,3,0,3,5,0,1,7,0,0,0,0,5,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,3,0,3,5,0,1,12,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,3,0,3,5,0,1,7,0,0,0,0,5,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,1,5,0])
]
theorem itemBoxes132 : items132.map Prod.fst = boxes63 := rfl
theorem checkedItems132 : items132.all (fun x => x.2.check (⟨63,⟨1,0,14,1⟩⟩ : Mode) x.1) = true := by decide +kernel
def items133 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,3,0,1,7,0,1,9,2,0,0,0,9,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,1,0,3,5,0,1,10,0,2,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,3,0,3,5,0,1,7,0,0,0,0,5,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,1,5,0])
]
theorem itemBoxes133 : items133.map Prod.fst = boxes63 := rfl
theorem checkedItems133 : items133.all (fun x => x.2.check (⟨63,⟨1,1,12,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items134 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,12,1,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,2,6,0,1,8,1,3,0,0,4,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,4,0,2,0,3,3,0])
]
theorem itemBoxes134 : items134.map Prod.fst = boxes63 := rfl
theorem checkedItems134 : items134.all (fun x => x.2.check (⟨63,⟨1,2,10,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items135 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,12,1,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,4,0,2,0,3,3,0])
]
theorem itemBoxes135 : items135.map Prod.fst = boxes63 := rfl
theorem checkedItems135 : items135.all (fun x => x.2.check (⟨63,⟨1,3,8,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items136 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,2,6,0,1,12,1,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,3,0,4,0,5,4,0])
]
theorem itemBoxes136 : items136.map Prod.fst = boxes63 := rfl
theorem checkedItems136 : items136.all (fun x => x.2.check (⟨63,⟨1,4,6,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items137 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes137 : items137.map Prod.fst = boxes63 := rfl
theorem checkedItems137 : items137.all (fun x => x.2.check (⟨63,⟨1,5,4,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items138 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes138 : items138.map Prod.fst = boxes63 := rfl
theorem checkedItems138 : items138.all (fun x => x.2.check (⟨63,⟨1,6,2,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items139 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes139 : items139.map Prod.fst = boxes63 := rfl
theorem checkedItems139 : items139.all (fun x => x.2.check (⟨63,⟨1,7,0,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items140 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,3,0,1,7,0,1,9,2,0,0,0,9,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,3,0,1,7,0,1,18,2,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,3,0,1,7,0,1,9,2,0,0,0,9,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,1,5,0])
]
theorem itemBoxes140 : items140.map Prod.fst = boxes63 := rfl
theorem checkedItems140 : items140.all (fun x => x.2.check (⟨63,⟨2,0,11,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items141 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,6,0,0])
]
theorem itemBoxes141 : items141.map Prod.fst = boxes63 := rfl
theorem checkedItems141 : items141.all (fun x => x.2.check (⟨63,⟨2,1,9,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items142 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,4,0,2,0,3,3,0])
]
theorem itemBoxes142 : items142.map Prod.fst = boxes63 := rfl
theorem checkedItems142 : items142.all (fun x => x.2.check (⟨63,⟨2,2,7,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items143 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,3,0,4,0,5,4,0])
]
theorem itemBoxes143 : items143.map Prod.fst = boxes63 := rfl
theorem checkedItems143 : items143.all (fun x => x.2.check (⟨63,⟨2,3,5,6⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
