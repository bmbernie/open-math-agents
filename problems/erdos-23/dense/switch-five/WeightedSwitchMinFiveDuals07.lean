import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items84 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,1,1,0,1,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [0,0,0,0,1,0,0,1,1,0,1,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,5,0,1,7,0,1,11,2,0,6,1,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,12,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes84 : items84.map Prod.fst = boxes61 := rfl
theorem checkedItems84 : items84.all (fun x => x.2.check (⟨61,⟨0,0,15,1⟩⟩ : Mode) x.1) = true := by decide +kernel
def items85 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,1,1,0,1,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,2,0,0,8,0,1,10,3,1,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes85 : items85.map Prod.fst = boxes61 := rfl
theorem checkedItems85 : items85.all (fun x => x.2.check (⟨61,⟨0,1,13,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items86 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes86 : items86.map Prod.fst = boxes61 := rfl
theorem checkedItems86 : items86.all (fun x => x.2.check (⟨61,⟨0,2,11,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items87 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,8,6,0,4,6,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,12,0,0,0])
]
theorem itemBoxes87 : items87.map Prod.fst = boxes61 := rfl
theorem checkedItems87 : items87.all (fun x => x.2.check (⟨61,⟨0,3,9,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items88 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,10,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,1,0,3,5,0,1,0,0,2,10,0,0,0])
]
theorem itemBoxes88 : items88.map Prod.fst = boxes61 := rfl
theorem checkedItems88 : items88.all (fun x => x.2.check (⟨61,⟨0,4,7,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items89 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,8,6,0,4,6,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,18,0,0,0])
]
theorem itemBoxes89 : items89.map Prod.fst = boxes61 := rfl
theorem checkedItems89 : items89.all (fun x => x.2.check (⟨61,⟨0,5,5,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items90 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,8,3,3,4,6,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,8,6,0,4,6,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [7,0,3,0,8,0,1,8,0,6,1,9,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [7,0,3,0,8,0,1,8,0,6,1,9,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,18,0,0,0])
]
theorem itemBoxes90 : items90.map Prod.fst = boxes61 := rfl
theorem checkedItems90 : items90.all (fun x => x.2.check (⟨61,⟨0,6,3,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items91 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [7,0,3,0,8,0,1,8,0,6,1,9,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [8,0,4,0,8,0,1,0,6,0,0,18,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [7,0,3,0,8,0,1,8,0,6,1,9,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0])
]
theorem itemBoxes91 : items91.map Prod.fst = boxes61 := rfl
theorem checkedItems91 : items91.all (fun x => x.2.check (⟨61,⟨0,7,1,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items92 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,1,1,0,1,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes92 : items92.map Prod.fst = boxes61 := rfl
theorem checkedItems92 : items92.all (fun x => x.2.check (⟨61,⟨1,0,12,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items93 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes93 : items93.map Prod.fst = boxes61 := rfl
theorem checkedItems93 : items93.all (fun x => x.2.check (⟨61,⟨1,1,10,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items94 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes94 : items94.map Prod.fst = boxes61 := rfl
theorem checkedItems94 : items94.all (fun x => x.2.check (⟨61,⟨1,2,8,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items95 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes95 : items95.map Prod.fst = boxes61 := rfl
theorem checkedItems95 : items95.all (fun x => x.2.check (⟨61,⟨1,3,6,6⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
