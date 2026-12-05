import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items48 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes48 : items48.map Prod.fst = boxes59 := rfl
theorem checkedItems48 : items48.all (fun x => x.2.check (⟨59,⟨1,2,6,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items49 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes49 : items49.map Prod.fst = boxes59 := rfl
theorem checkedItems49 : items49.all (fun x => x.2.check (⟨59,⟨1,3,4,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items50 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes50 : items50.map Prod.fst = boxes59 := rfl
theorem checkedItems50 : items50.all (fun x => x.2.check (⟨59,⟨1,4,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items51 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,1,0,0,8,0,1,0,5,0,9,1,9,0]),
(boxLiteral [6,6,3,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [6,6,4,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,8,0,1,0,5,1,8,2,8,0]),
(boxLiteral [8,3,3,1,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [8,4,4,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,7,0,8,0,1,0,0,4,5,5,0,10]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes51 : items51.map Prod.fst = boxes59 := rfl
theorem checkedItems51 : items51.all (fun x => x.2.check (⟨59,⟨1,5,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items52 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,3,1,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [2,0,0,0,8,0,1,0,3,9,0,4,5,3]),
(boxLiteral [8,4,4,1,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,5,5,0,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,1,0,0],.plain [3,5,1,2,6,0,1,0,0,0,7,0,9,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes52 : items52.map Prod.fst = boxes59 := rfl
theorem checkedItems52 : items52.all (fun x => x.2.check (⟨59,⟨2,0,7,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items53 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes53 : items53.map Prod.fst = boxes59 := rfl
theorem checkedItems53 : items53.all (fun x => x.2.check (⟨59,⟨2,1,5,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items54 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes54 : items54.map Prod.fst = boxes59 := rfl
theorem checkedItems54 : items54.all (fun x => x.2.check (⟨59,⟨2,2,3,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items55 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes55 : items55.map Prod.fst = boxes59 := rfl
theorem checkedItems55 : items55.all (fun x => x.2.check (⟨59,⟨2,3,1,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items56 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [2,4,0,0,8,0,1,0,3,9,0,0,12,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,7,1,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0])
]
theorem itemBoxes56 : items56.map Prod.fst = boxes59 := rfl
theorem checkedItems56 : items56.all (fun x => x.2.check (⟨59,⟨3,0,4,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items57 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes57 : items57.map Prod.fst = boxes59 := rfl
theorem checkedItems57 : items57.all (fun x => x.2.check (⟨59,⟨3,1,2,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items58 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [6,6,4,0,0,0],.plain [10,2,6,0,8,0,1,0,4,0,0,20,0,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,5,0,8,0,1,0,0,9,0,7,0,8]),
(boxLiteral [8,4,4,1,0,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [8,5,3,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [8,5,5,0,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,18,0,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,7,0,8,0,1,0,0,4,5,5,0,10]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes58 : items58.map Prod.fst = boxes59 := rfl
theorem checkedItems58 : items58.all (fun x => x.2.check (⟨59,⟨3,2,0,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items59 : List (GainBox × BoxDual) := [
(boxLiteral [6,6,2,2,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,3,1,0,0],.plain [1,3,0,0,8,0,1,0,4,0,9,0,11,0]),
(boxLiteral [6,6,4,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,6,1,1,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [8,3,3,1,1,0],.plain [5,0,3,0,8,0,1,0,0,9,0,7,2,6]),
(boxLiteral [8,4,4,1,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [8,5,3,1,0,0],.plain [2,4,0,0,8,0,1,0,3,1,8,0,12,0]),
(boxLiteral [8,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [8,8,1,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [16,3,2,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,2,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,1,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0])
]
theorem itemBoxes59 : items59.map Prod.fst = boxes59 := rfl
theorem checkedItems59 : items59.all (fun x => x.2.check (⟨59,⟨4,0,1,11⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
