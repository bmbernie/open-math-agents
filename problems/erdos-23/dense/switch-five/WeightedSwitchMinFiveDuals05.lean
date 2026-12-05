import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items60 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,12,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [2,1,0,3,5,0,1,0,0,2,4,6,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [4,6,0,3,5,0,1,0,0,0,4,0,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0])
]
theorem itemBoxes60 : items60.map Prod.fst = boxes60 := rfl
theorem checkedItems60 : items60.all (fun x => x.2.check (⟨60,⟨0,0,14,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items61 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,12,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [2,1,0,3,5,0,1,0,0,2,4,6,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0]),
(boxLiteral [16,5,2,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0])
]
theorem itemBoxes61 : items61.map Prod.fst = boxes60 := rfl
theorem checkedItems61 : items61.all (fun x => x.2.check (⟨60,⟨0,1,12,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items62 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,3,3,3,4,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,12,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [3,0,1,2,6,0,1,2,0,4,3,7,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [4,1,0,3,5,0,1,0,0,2,2,5,3,0]),
(boxLiteral [16,5,2,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0])
]
theorem itemBoxes62 : items62.map Prod.fst = boxes60 := rfl
theorem checkedItems62 : items62.all (fun x => x.2.check (⟨60,⟨0,2,10,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items63 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,3,3,3,4,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,4,10,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,12,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,11,0,0])
]
theorem itemBoxes63 : items63.map Prod.fst = boxes60 := rfl
theorem checkedItems63 : items63.all (fun x => x.2.check (⟨60,⟨0,3,8,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items64 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,3,3,3,4,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,4,10,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,11,0,0])
]
theorem itemBoxes64 : items64.map Prod.fst = boxes60 := rfl
theorem checkedItems64 : items64.all (fun x => x.2.check (⟨60,⟨0,4,6,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items65 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [4,0,0,0,8,0,1,3,3,3,4,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,17,0,0])
]
theorem itemBoxes65 : items65.map Prod.fst = boxes60 := rfl
theorem checkedItems65 : items65.all (fun x => x.2.check (⟨60,⟨0,5,4,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items66 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [7,0,3,0,8,0,1,6,0,6,1,11,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0])
]
theorem itemBoxes66 : items66.map Prod.fst = boxes60 := rfl
theorem checkedItems66 : items66.all (fun x => x.2.check (⟨60,⟨0,6,2,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items67 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [8,0,5,0,8,0,1,8,0,6,0,10,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [8,0,4,0,8,0,1,0,6,0,0,10,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [10,2,6,0,8,0,1,0,4,0,0,20,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,5,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0])
]
theorem itemBoxes67 : items67.map Prod.fst = boxes60 := rfl
theorem checkedItems67 : items67.all (fun x => x.2.check (⟨60,⟨0,7,0,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items68 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,2,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,3,0,1,7,0,1,0,2,0,8,10,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [2,1,0,3,5,0,1,0,0,2,4,6,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [4,6,0,3,5,0,1,0,0,0,4,0,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,8,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,6,6,0,0])
]
theorem itemBoxes68 : items68.map Prod.fst = boxes60 := rfl
theorem checkedItems68 : items68.all (fun x => x.2.check (⟨60,⟨1,0,11,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items69 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,3,0,1,7,0,1,0,2,0,8,10,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,11,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes69 : items69.map Prod.fst = boxes60 := rfl
theorem checkedItems69 : items69.all (fun x => x.2.check (⟨60,⟨1,1,9,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items70 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes70 : items70.map Prod.fst = boxes60 := rfl
theorem checkedItems70 : items70.all (fun x => x.2.check (⟨60,⟨1,2,7,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items71 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes71 : items71.map Prod.fst = boxes60 := rfl
theorem checkedItems71 : items71.all (fun x => x.2.check (⟨60,⟨1,3,5,7⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
