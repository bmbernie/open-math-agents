import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items120 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,18,0,0,0])
]
theorem itemBoxes120 : items120.map Prod.fst = boxes62 := rfl
theorem checkedItems120 : items120.all (fun x => x.2.check (⟨62,⟨2,2,6,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items121 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes121 : items121.map Prod.fst = boxes62 := rfl
theorem checkedItems121 : items121.all (fun x => x.2.check (⟨62,⟨2,3,4,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items122 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes122 : items122.map Prod.fst = boxes62 := rfl
theorem checkedItems122 : items122.all (fun x => x.2.check (⟨62,⟨2,4,2,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items123 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes123 : items123.map Prod.fst = boxes62 := rfl
theorem checkedItems123 : items123.all (fun x => x.2.check (⟨62,⟨2,5,0,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items124 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes124 : items124.map Prod.fst = boxes62 := rfl
theorem checkedItems124 : items124.all (fun x => x.2.check (⟨62,⟨3,0,7,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items125 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,10,0,10,0])
]
theorem itemBoxes125 : items125.map Prod.fst = boxes62 := rfl
theorem checkedItems125 : items125.all (fun x => x.2.check (⟨62,⟨3,1,5,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items126 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes126 : items126.map Prod.fst = boxes62 := rfl
theorem checkedItems126 : items126.all (fun x => x.2.check (⟨62,⟨3,2,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items127 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes127 : items127.map Prod.fst = boxes62 := rfl
theorem checkedItems127 : items127.all (fun x => x.2.check (⟨62,⟨3,3,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items128 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,10,0,10,0])
]
theorem itemBoxes128 : items128.map Prod.fst = boxes62 := rfl
theorem checkedItems128 : items128.all (fun x => x.2.check (⟨62,⟨4,0,4,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items129 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,10,0,10,0])
]
theorem itemBoxes129 : items129.map Prod.fst = boxes62 := rfl
theorem checkedItems129 : items129.all (fun x => x.2.check (⟨62,⟨4,1,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items130 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes130 : items130.map Prod.fst = boxes62 := rfl
theorem checkedItems130 : items130.all (fun x => x.2.check (⟨62,⟨4,2,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items131 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,10,5,1,8,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,7,0,6,3,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,10,0,10,0])
]
theorem itemBoxes131 : items131.map Prod.fst = boxes62 := rfl
theorem checkedItems131 : items131.all (fun x => x.2.check (⟨62,⟨5,0,1,10⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
