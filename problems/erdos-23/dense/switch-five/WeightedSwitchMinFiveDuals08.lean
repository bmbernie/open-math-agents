import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items96 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,14,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0])
]
theorem itemBoxes96 : items96.map Prod.fst = boxes61 := rfl
theorem checkedItems96 : items96.all (fun x => x.2.check (⟨61,⟨1,4,4,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items97 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0])
]
theorem itemBoxes97 : items97.map Prod.fst = boxes61 := rfl
theorem checkedItems97 : items97.all (fun x => x.2.check (⟨61,⟨1,5,2,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items98 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [8,0,4,0,8,0,1,0,6,0,0,18,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0])
]
theorem itemBoxes98 : items98.map Prod.fst = boxes61 := rfl
theorem checkedItems98 : items98.all (fun x => x.2.check (⟨61,⟨1,6,0,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items99 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,12,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes99 : items99.map Prod.fst = boxes61 := rfl
theorem checkedItems99 : items99.all (fun x => x.2.check (⟨61,⟨2,0,9,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items100 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes100 : items100.map Prod.fst = boxes61 := rfl
theorem checkedItems100 : items100.all (fun x => x.2.check (⟨61,⟨2,1,7,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items101 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,10,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes101 : items101.map Prod.fst = boxes61 := rfl
theorem checkedItems101 : items101.all (fun x => x.2.check (⟨61,⟨2,2,5,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items102 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,8,0,1,8,6,0,8,2,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes102 : items102.map Prod.fst = boxes61 := rfl
theorem checkedItems102 : items102.all (fun x => x.2.check (⟨61,⟨2,3,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items103 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,8,0,1,0,6,0,8,10,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0])
]
theorem itemBoxes103 : items103.map Prod.fst = boxes61 := rfl
theorem checkedItems103 : items103.all (fun x => x.2.check (⟨61,⟨2,4,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items104 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [1,3,0,0,8,0,1,11,4,0,9,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes104 : items104.map Prod.fst = boxes61 := rfl
theorem checkedItems104 : items104.all (fun x => x.2.check (⟨61,⟨3,0,6,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items105 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,12,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes105 : items105.map Prod.fst = boxes61 := rfl
theorem checkedItems105 : items105.all (fun x => x.2.check (⟨61,⟨3,1,4,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items106 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,8,0,1,8,5,1,8,2,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,1,0,0,8,0,1,9,5,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,0,0,0,8,0,1,8,3,3,6,4,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes106 : items106.map Prod.fst = boxes61 := rfl
theorem checkedItems106 : items106.all (fun x => x.2.check (⟨61,⟨3,2,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items107 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,8,0,1,8,5,1,8,2,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,0,0,0,8,0,1,8,6,0,8,2,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [0,0,0,0,8,0,1,8,5,1,8,2,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,20,0,0,0])
]
theorem itemBoxes107 : items107.map Prod.fst = boxes61 := rfl
theorem checkedItems107 : items107.all (fun x => x.2.check (⟨61,⟨3,3,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
