import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items108 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [1,3,0,0,8,0,1,11,4,0,9,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [1,2,0,0,8,0,1,10,4,0,9,1,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes108 : items108.map Prod.fst = boxes61 := rfl
theorem checkedItems108 : items108.all (fun x => x.2.check (⟨61,⟨4,0,3,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items109 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,1,0,0,8,0,1,9,5,0,9,1,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,1,0,0,8,0,1,0,5,0,9,10,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [1,3,0,0,8,0,1,11,4,0,9,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,8,0,6,3,7,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,2,0,0,8,0,1,10,3,1,8,2,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [2,2,0,0,8,0,1,0,3,1,8,12,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,15,0,0])
]
theorem itemBoxes109 : items109.map Prod.fst = boxes61 := rfl
theorem checkedItems109 : items109.all (fun x => x.2.check (⟨61,⟨4,1,1,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items110 : List (GainBox × BoxDual) := [
(boxLiteral [5,3,2,1,1,1],.plain [0,2,0,0,8,0,1,10,5,0,9,0,0,0]),
(boxLiteral [5,5,2,0,0,0],.plain [0,1,0,0,8,0,1,0,5,0,9,10,0,0]),
(boxLiteral [6,3,2,2,0,0],.plain [1,3,0,0,8,0,1,11,4,0,9,0,0,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,4,3,0,8,0,1,12,0,4,5,3,0,0]),
(boxLiteral [7,3,2,1,0,0],.plain [2,4,0,0,8,0,1,12,3,1,8,0,0,0]),
(boxLiteral [7,4,2,0,0,0],.plain [1,2,0,0,8,0,1,0,4,0,9,11,0,0]),
(boxLiteral [16,4,0,0,0,0],.plain [5,2,3,0,8,0,1,0,0,4,20,0,0,0])
]
theorem itemBoxes110 : items110.map Prod.fst = boxes61 := rfl
theorem checkedItems110 : items110.all (fun x => x.2.check (⟨61,⟨5,0,0,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items111 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [4,0,0,0,8,0,1,14,3,3,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,7,0,5,0])
]
theorem itemBoxes111 : items111.map Prod.fst = boxes62 := rfl
theorem checkedItems111 : items111.all (fun x => x.2.check (⟨62,⟨1,0,13,2⟩⟩ : Mode) x.1) = true := by decide +kernel
def items112 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [4,0,0,0,8,0,1,14,3,3,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,7,0,5,0])
]
theorem itemBoxes112 : items112.map Prod.fst = boxes62 := rfl
theorem checkedItems112 : items112.all (fun x => x.2.check (⟨62,⟨1,1,11,3⟩⟩ : Mode) x.1) = true := by decide +kernel
def items113 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [4,0,0,0,8,0,1,14,3,3,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,1,0,3,5,0,1,0,0,2,7,0,3,0])
]
theorem itemBoxes113 : items113.map Prod.fst = boxes62 := rfl
theorem checkedItems113 : items113.all (fun x => x.2.check (⟨62,⟨1,2,9,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items114 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [4,0,0,0,8,0,1,14,3,7,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [4,0,0,0,8,0,1,6,3,7,0,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [4,0,0,0,8,0,1,6,3,7,0,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [3,0,1,2,6,0,1,0,0,4,8,0,4,0])
]
theorem itemBoxes114 : items114.map Prod.fst = boxes62 := rfl
theorem checkedItems114 : items114.all (fun x => x.2.check (⟨62,⟨1,3,7,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items115 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [4,0,0,0,8,0,1,14,3,3,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [4,0,0,0,8,0,1,6,3,3,4,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [7,0,3,0,8,0,1,9,0,6,1,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes115 : items115.map Prod.fst = boxes62 := rfl
theorem checkedItems115 : items115.all (fun x => x.2.check (⟨62,⟨1,4,5,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items116 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [7,0,3,0,8,0,1,17,0,6,1,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [7,0,3,0,8,0,1,9,0,6,1,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [7,0,3,0,8,0,1,9,0,6,1,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes116 : items116.map Prod.fst = boxes62 := rfl
theorem checkedItems116 : items116.all (fun x => x.2.check (⟨62,⟨1,5,3,7⟩⟩ : Mode) x.1) = true := by decide +kernel
def items117 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [7,0,3,0,8,0,1,17,0,6,1,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [7,0,3,0,8,0,1,9,0,6,1,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [5,0,3,0,8,0,1,15,0,6,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [7,0,3,0,8,0,1,9,0,6,1,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0])
]
theorem itemBoxes117 : items117.map Prod.fst = boxes62 := rfl
theorem checkedItems117 : items117.all (fun x => x.2.check (⟨62,⟨1,6,1,8⟩⟩ : Mode) x.1) = true := by decide +kernel
def items118 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,7,0,5,0])
]
theorem itemBoxes118 : items118.map Prod.fst = boxes62 := rfl
theorem checkedItems118 : items118.all (fun x => x.2.check (⟨62,⟨2,0,10,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items119 : List (GainBox × BoxDual) := [
(boxLiteral [5,2,2,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [6,2,2,2,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [7,1,1,1,1,1],.plain [2,0,0,0,8,0,1,12,3,3,6,0,0,0]),
(boxLiteral [7,2,2,1,0,0],.plain [2,0,0,0,8,0,1,4,3,3,6,0,8,0]),
(boxLiteral [16,2,0,0,0,0],.plain [2,3,0,3,5,0,1,0,0,0,7,0,5,0])
]
theorem itemBoxes119 : items119.map Prod.fst = boxes62 := rfl
theorem checkedItems119 : items119.all (fun x => x.2.check (⟨62,⟨2,1,8,5⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
