import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items72 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes72 : items72.map Prod.fst = boxes60 := rfl
theorem checkedItems72 : items72.all (fun x => x.2.check (⟨60,⟨1,4,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items73 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [4,0,0,0,8,0,1,0,6,0,4,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes73 : items73.map Prod.fst = boxes60 := rfl
theorem checkedItems73 : items73.all (fun x => x.2.check (⟨60,⟨1,5,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items74 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,2,0,0,8,0,1,3,3,1,8,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,3,0,1,7,0,1,0,2,0,8,10,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [7,11,3,3,13,0,2,0,0,2,13,0,21,0]),
(boxLiteral [16,5,2,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes74 : items74.map Prod.fst = boxes60 := rfl
theorem checkedItems74 : items74.all (fun x => x.2.check (⟨60,⟨2,0,8,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items75 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes75 : items75.map Prod.fst = boxes60 := rfl
theorem checkedItems75 : items75.all (fun x => x.2.check (⟨60,⟨2,1,6,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items76 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes76 : items76.map Prod.fst = boxes60 := rfl
theorem checkedItems76 : items76.all (fun x => x.2.check (⟨60,⟨2,2,4,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items77 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [2,0,0,0,8,0,1,3,3,3,6,9,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes77 : items77.map Prod.fst = boxes60 := rfl
theorem checkedItems77 : items77.all (fun x => x.2.check (⟨60,⟨2,3,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items78 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [5,0,5,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [6,6,2,0,0,0],.plain [0,0,0,0,8,0,1,0,6,0,8,10,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,5,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes78 : items78.map Prod.fst = boxes60 := rfl
theorem checkedItems78 : items78.all (fun x => x.2.check (⟨60,⟨2,4,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items79 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [1,2,0,0,8,0,1,3,4,0,9,8,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes79 : items79.map Prod.fst = boxes60 := rfl
theorem checkedItems79 : items79.all (fun x => x.2.check (⟨60,⟨3,0,5,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items80 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,8,0,1,3,5,1,8,7,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes80 : items80.map Prod.fst = boxes60 := rfl
theorem checkedItems80 : items80.all (fun x => x.2.check (⟨60,⟨3,1,3,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items81 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,0,0,0,8,0,1,3,5,1,8,7,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes81 : items81.map Prod.fst = boxes60 := rfl
theorem checkedItems81 : items81.all (fun x => x.2.check (⟨60,⟨3,2,1,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items82 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,1,0,0,8,0,1,3,5,0,9,7,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,3,0,8,0,1,6,0,6,3,9,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,9,0,0])
]
theorem itemBoxes82 : items82.map Prod.fst = boxes60 := rfl
theorem checkedItems82 : items82.all (fun x => x.2.check (⟨60,⟨4,0,2,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items83 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,1,6,0,8,0,1,9,5,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,1,1,1,1,1],.plain [5,0,5,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [16,3,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes83 : items83.map Prod.fst = boxes60 := rfl
theorem checkedItems83 : items83.all (fun x => x.2.check (⟨60,⟨4,1,0,11⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
