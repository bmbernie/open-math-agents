import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items144 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes144 : items144.map Prod.fst = boxes63 := rfl
theorem checkedItems144 : items144.all (fun x => x.2.check (⟨63,⟨2,4,3,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items145 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes145 : items145.map Prod.fst = boxes63 := rfl
theorem checkedItems145 : items145.all (fun x => x.2.check (⟨63,⟨2,5,1,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items146 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [1,2,0,0,8,0,1,20,4,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,6,0,0])
]
theorem itemBoxes146 : items146.map Prod.fst = boxes63 := rfl
theorem checkedItems146 : items146.all (fun x => x.2.check (⟨63,⟨3,0,8,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items147 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,1,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,6,0,0,0,1,5,0])
]
theorem itemBoxes147 : items147.map Prod.fst = boxes63 := rfl
theorem checkedItems147 : items147.all (fun x => x.2.check (⟨63,⟨3,1,6,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items148 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,18,5,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes148 : items148.map Prod.fst = boxes63 := rfl
theorem checkedItems148 : items148.all (fun x => x.2.check (⟨63,⟨3,2,4,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items149 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,18,5,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes149 : items149.map Prod.fst = boxes63 := rfl
theorem checkedItems149 : items149.all (fun x => x.2.check (⟨63,⟨3,3,2,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items150 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,18,5,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [5,0,3,0,8,0,1,10,0,6,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,15,0,0])
]
theorem itemBoxes150 : items150.map Prod.fst = boxes63 := rfl
theorem checkedItems150 : items150.all (fun x => x.2.check (⟨63,⟨3,4,0,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items151 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,1,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [1,2,0,0,8,0,1,10,4,0,0,0,10,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,4,1,2,6,0,1,7,0,0,0,1,8,0])
]
theorem itemBoxes151 : items151.map Prod.fst = boxes63 := rfl
theorem checkedItems151 : items151.all (fun x => x.2.check (⟨63,⟨4,0,5,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items152 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,1,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [1,2,0,0,8,0,1,10,4,0,0,0,10,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,18,3,3,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,5,0,4,0,5,10,0])
]
theorem itemBoxes152 : items152.map Prod.fst = boxes63 := rfl
theorem checkedItems152 : items152.all (fun x => x.2.check (⟨63,⟨4,1,3,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items153 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,0,0,0,8,0,1,18,5,1,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [0,0,0,0,8,0,1,10,5,1,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,10,3,3,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,3,0,6,0,7,8,0])
]
theorem itemBoxes153 : items153.map Prod.fst = boxes63 := rfl
theorem checkedItems153 : items153.all (fun x => x.2.check (⟨63,⟨4,2,1,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items154 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,1,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [0,1,0,0,8,0,1,10,5,0,0,0,9,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,2,0,0,8,0,1,20,3,1,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [1,2,0,0,8,0,1,10,4,0,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,5,0,4,0,5,10,0])
]
theorem itemBoxes154 : items154.map Prod.fst = boxes63 := rfl
theorem checkedItems154 : items154.all (fun x => x.2.check (⟨63,⟨5,0,2,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items155 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [0,1,0,0,8,0,1,19,5,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [0,1,0,0,8,0,1,10,5,0,0,0,9,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,18,0,6,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [1,2,0,0,8,0,1,10,4,0,0,0,10,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,2,3,0,8,0,1,5,0,4,0,5,10,0])
]
theorem itemBoxes155 : items155.map Prod.fst = boxes63 := rfl
theorem checkedItems155 : items155.all (fun x => x.2.check (⟨63,⟨5,1,0,10⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
