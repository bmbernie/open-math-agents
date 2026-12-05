import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items36 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [7,4,4,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [2,4,0,0,8,0,1,0,3,9,0,0,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,9,3]),
(boxLiteral [8,5,3,1,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,14,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,8,2,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes36 : items36.map Prod.fst = boxes58 := rfl
theorem checkedItems36 : items36.all (fun x => x.2.check (⟨58,⟨3,0,3,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items37 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,4,4,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes37 : items37.map Prod.fst = boxes58 := rfl
theorem checkedItems37 : items37.all (fun x => x.2.check (⟨58,⟨3,1,1,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items38 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [7,4,4,1,1,0],.plain [5,4,9,0,8,0,1,0,0,9,0,3,0,12]),
(boxLiteral [7,5,2,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [1,3,8,0,8,0,1,0,4,0,9,0,0,11]),
(boxLiteral [8,5,3,1,1,0],.plain [5,4,9,0,8,0,1,0,0,4,5,3,0,12]),
(boxLiteral [8,6,3,2,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,8,4,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,4,3,0,8,0,1,0,0,4,8,0,12,0]),
(boxLiteral [16,3,3,1,1,0],.plain [5,4,9,0,8,0,1,0,0,9,0,3,0,12]),
(boxLiteral [16,3,3,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,5,5,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,20,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,4,9,0,8,0,1,0,0,4,5,3,0,12]),
(boxLiteral [16,6,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes38 : items38.map Prod.fst = boxes58 := rfl
theorem checkedItems38 : items38.all (fun x => x.2.check (⟨58,⟨4,0,0,12⟩⟩ : Mode) x.1) = true := by decide +kernel
def items39 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,1,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,3,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,4,0,0,8,0,1,0,3,1,6,2,12,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,14,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [16,3,2,1,1,1],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0]),
(boxLiteral [16,5,2,1,0,0],.plain [4,6,0,3,5,0,1,0,0,0,4,0,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,3,5,0,1,0,0,0,6,1,5,0]),
(boxLiteral [16,7,1,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0])
]
theorem itemBoxes39 : items39.map Prod.fst = boxes59 := rfl
theorem checkedItems39 : items39.all (fun x => x.2.check (⟨59,⟨0,0,13,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items40 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,3,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,3,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [4,1,0,3,5,0,1,0,0,2,2,5,3,0]),
(boxLiteral [16,5,2,1,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0]),
(boxLiteral [16,6,1,1,1,0],.plain [2,3,0,3,5,0,1,0,0,0,6,1,5,0]),
(boxLiteral [16,7,1,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0])
]
theorem itemBoxes40 : items40.map Prod.fst = boxes59 := rfl
theorem checkedItems40 : items40.all (fun x => x.2.check (⟨59,⟨0,1,11,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items41 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,3,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,3,0,1,7,0,1,0,2,0,6,3,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes41 : items41.map Prod.fst = boxes59 := rfl
theorem checkedItems41 : items41.all (fun x => x.2.check (⟨59,⟨0,2,9,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items42 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes42 : items42.map Prod.fst = boxes59 := rfl
theorem checkedItems42 : items42.all (fun x => x.2.check (⟨59,⟨0,3,7,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items43 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes43 : items43.map Prod.fst = boxes59 := rfl
theorem checkedItems43 : items43.all (fun x => x.2.check (⟨59,⟨0,4,5,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items44 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [8,0,4,0,8,0,1,0,6,0,0,18,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,7,1,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0])
]
theorem itemBoxes44 : items44.map Prod.fst = boxes59 := rfl
theorem checkedItems44 : items44.all (fun x => x.2.check (⟨59,⟨0,5,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items45 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,8,0,1,0,5,1,8,2,8,0]),
(boxLiteral [6,6,3,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,0,0,0,8,0,1,0,3,3,6,4,8,0]),
(boxLiteral [8,3,3,1,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [8,4,4,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,7,1,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0])
]
theorem itemBoxes45 : items45.map Prod.fst = boxes59 := rfl
theorem checkedItems45 : items45.all (fun x => x.2.check (⟨59,⟨0,6,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items46 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,3,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,4,0,0,8,0,1,0,3,1,6,2,12,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [2,3,0,1,7,0,1,0,2,0,8,1,9,0]),
(boxLiteral [16,3,2,1,1,1],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [4,6,1,2,6,0,1,0,0,0,6,0,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes46 : items46.map Prod.fst = boxes59 := rfl
theorem checkedItems46 : items46.all (fun x => x.2.check (⟨59,⟨1,0,10,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items47 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes47 : items47.map Prod.fst = boxes59 := rfl
theorem checkedItems47 : items47.all (fun x => x.2.check (⟨59,⟨1,1,8,6⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
