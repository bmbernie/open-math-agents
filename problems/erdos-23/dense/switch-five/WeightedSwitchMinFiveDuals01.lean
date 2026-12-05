import WeightedSwitchMinFiveCover
namespace Erdos23SwitchSat.MinFive
set_option maxRecDepth 95000
set_option maxHeartbeats 0
def items12 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,5,2,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,7,4,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,5,3,2,2,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,3,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,5,5,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,4,2,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,10,2,1,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes12 : items12.map Prod.fst = boxes57 := rfl
theorem checkedItems12 : items12.all (fun x => x.2.check (⟨57,⟨1,2,4,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items13 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,5,5,2,1,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,1,7]),
(boxLiteral [7,7,4,1,1,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,1,9]),
(boxLiteral [8,5,3,2,2,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,3,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,0,3,0,8,0,1,0,0,6,3,7,2,6]),
(boxLiteral [16,5,5,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes13 : items13.map Prod.fst = boxes57 := rfl
theorem checkedItems13 : items13.all (fun x => x.2.check (⟨57,⟨1,3,2,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items14 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [7,4,4,2,2,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,5,5,2,1,0],.plain [8,0,5,0,8,0,1,0,0,6,0,10,0,8]),
(boxLiteral [7,7,4,1,1,0],.plain [10,2,7,0,8,0,1,0,0,4,0,10,0,10]),
(boxLiteral [8,5,3,2,2,0],.plain [5,0,5,0,8,0,1,0,0,6,3,7,0,8]),
(boxLiteral [16,3,3,2,1,1],.plain [1,0,1,0,1,0,0,0,0,1,0,1,1,0]),
(boxLiteral [16,4,4,4,0,0],.plain [1,0,1,0,1,0,0,0,0,2,0,0,1,0]),
(boxLiteral [16,5,3,1,1,1],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,0,5,0,8,0,1,0,0,6,3,7,0,8]),
(boxLiteral [16,5,5,2,0,0],.plain [8,0,4,0,8,0,1,0,0,6,0,10,8,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,6,4,2,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [10,2,7,0,8,0,1,0,0,4,0,10,0,10]),
(boxLiteral [16,7,4,1,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes14 : items14.map Prod.fst = boxes57 := rfl
theorem checkedItems14 : items14.all (fun x => x.2.check (⟨57,⟨1,4,0,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items15 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [2,0,0,0,8,0,1,0,3,9,0,4,5,3]),
(boxLiteral [7,5,5,2,1,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,9,3]),
(boxLiteral [7,7,4,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,5,3,2,2,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [16,3,3,2,1,1],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,6,6]),
(boxLiteral [16,5,5,2,0,0],.plain [7,4,3,0,8,0,1,0,0,7,0,5,12,0]),
(boxLiteral [16,6,3,3,0,0],.plain [7,11,3,3,13,0,2,0,0,2,13,0,21,0]),
(boxLiteral [16,6,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,7,1,1,1,1],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,7,3,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [7,4,3,0,8,0,1,0,0,4,3,5,12,0]),
(boxLiteral [16,8,2,2,0,0],.plain [3,5,1,2,6,0,1,0,0,0,7,0,9,0]),
(boxLiteral [16,10,2,1,0,0],.plain [3,5,1,2,6,0,1,0,0,0,7,0,9,0]),
(boxLiteral [16,10,4,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes15 : items15.map Prod.fst = boxes57 := rfl
theorem checkedItems15 : items15.all (fun x => x.2.check (⟨57,⟨2,0,5,9⟩⟩ : Mode) x.1) = true := by decide +kernel
def items16 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,5,5,2,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,7,4,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,5,3,2,2,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,3,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,5,5,2,0,0],.plain [7,4,3,0,8,0,1,0,0,7,0,5,12,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,4,3,0,8,0,1,0,0,4,8,0,12,0]),
(boxLiteral [16,6,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [7,11,3,3,13,0,2,0,0,2,13,0,21,0]),
(boxLiteral [16,10,2,1,0,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,10,4,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes16 : items16.map Prod.fst = boxes57 := rfl
theorem checkedItems16 : items16.all (fun x => x.2.check (⟨57,⟨2,1,3,10⟩⟩ : Mode) x.1) = true := by decide +kernel
def items17 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,5,5,2,1,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,7,4,1,1,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,1,9]),
(boxLiteral [8,5,3,2,2,0],.plain [5,2,7,0,8,0,1,0,0,4,5,5,0,10]),
(boxLiteral [16,3,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [5,0,3,0,8,0,1,0,0,6,3,7,8,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,5,5,2,0,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,1,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,4,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes17 : items17.map Prod.fst = boxes57 := rfl
theorem checkedItems17 : items17.all (fun x => x.2.check (⟨57,⟨2,2,1,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items18 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,2,2,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,5,5,2,1,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,6,6]),
(boxLiteral [7,7,4,1,1,0],.plain [1,2,0,0,8,0,1,0,4,0,9,1,7,3]),
(boxLiteral [8,5,3,2,2,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,3,3,2,1,1],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,6,6]),
(boxLiteral [16,5,5,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,7,4,1,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,8,2,2,0,0],.plain [7,11,3,3,13,0,2,0,0,2,13,0,21,0]),
(boxLiteral [16,10,2,1,0,0],.plain [3,5,1,2,6,0,1,0,0,0,7,0,9,0]),
(boxLiteral [16,10,4,0,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes18 : items18.map Prod.fst = boxes57 := rfl
theorem checkedItems18 : items18.all (fun x => x.2.check (⟨57,⟨3,0,2,11⟩⟩ : Mode) x.1) = true := by decide +kernel
def items19 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,3,2,1,1],.plain [1,2,0,0,8,0,1,0,4,0,9,1,10,0]),
(boxLiteral [7,4,4,2,2,0],.plain [5,4,9,0,8,0,1,0,0,9,0,3,0,12]),
(boxLiteral [7,5,5,2,1,0],.plain [1,0,1,0,1,0,0,0,0,1,0,1,0,1]),
(boxLiteral [7,7,4,1,1,0],.plain [1,2,7,0,8,0,1,0,4,0,9,1,0,10]),
(boxLiteral [8,5,3,2,2,0],.plain [5,4,9,0,8,0,1,0,0,4,5,3,0,12]),
(boxLiteral [16,3,3,2,1,1],.plain [5,0,3,0,8,0,1,0,0,9,0,7,8,0]),
(boxLiteral [16,4,4,4,0,0],.plain [5,4,3,0,8,0,1,0,0,12,0,0,12,0]),
(boxLiteral [16,5,3,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,5,3,2,1,0],.plain [5,4,9,0,8,0,1,0,0,4,5,3,0,12]),
(boxLiteral [16,5,5,2,0,0],.plain [5,4,3,0,8,0,1,0,0,9,0,3,12,0]),
(boxLiteral [16,6,3,3,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,6,4,2,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,7,1,1,1,1],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,7,3,1,1,0],.plain [5,2,7,0,8,0,1,0,0,4,5,5,0,10]),
(boxLiteral [16,7,4,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,8,2,2,0,0],.plain [5,4,3,0,8,0,1,0,0,4,5,3,12,0]),
(boxLiteral [16,10,2,1,0,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,10,0]),
(boxLiteral [16,10,4,0,0,0],.plain [10,2,6,0,8,0,1,0,0,4,0,10,10,0]),
(boxLiteral [16,16,0,0,0,0],.plain [3,4,1,2,6,0,1,0,0,0,16,0,0,0])
]
theorem itemBoxes19 : items19.map Prod.fst = boxes57 := rfl
theorem checkedItems19 : items19.all (fun x => x.2.check (⟨57,⟨3,1,0,12⟩⟩ : Mode) x.1) = true := by decide +kernel
def items20 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [0,0,0,0,1,0,0,0,1,1,0,0,1,0]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,5,3,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [4,6,0,3,5,0,1,0,0,0,4,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [9,13,1,5,11,0,2,0,0,9,0,0,19,0]),
(boxLiteral [16,4,4,1,0,0],.plain [9,13,1,5,11,0,2,0,0,9,0,0,19,0]),
(boxLiteral [16,5,3,1,0,0],.plain [9,13,1,5,11,0,2,0,0,0,9,0,19,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [9,13,1,5,11,0,2,0,0,0,9,0,19,0]),
(boxLiteral [16,8,2,0,0,0],.plain [4,3,0,3,5,0,1,0,0,0,4,3,5,0])
]
theorem itemBoxes20 : items20.map Prod.fst = boxes58 := rfl
theorem checkedItems20 : items20.all (fun x => x.2.check (⟨58,⟨0,0,12,4⟩⟩ : Mode) x.1) = true := by decide +kernel
def items21 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,4,0,0,8,0,1,0,3,7,0,2,12,0]),
(boxLiteral [8,5,2,2,1,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,5,3,1,1,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,7,3]),
(boxLiteral [8,6,3,2,0,0],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [3,4,1,2,6,0,1,0,0,0,7,1,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [7,4,3,0,8,0,1,0,0,7,0,5,12,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes21 : items21.map Prod.fst = boxes58 := rfl
theorem checkedItems21 : items21.all (fun x => x.2.check (⟨58,⟨0,1,10,5⟩⟩ : Mode) x.1) = true := by decide +kernel
def items22 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,5,3]),
(boxLiteral [7,5,2,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,6,1,1,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,10,0,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,5,3]),
(boxLiteral [8,6,3,2,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,6,1,1,1,0],.plain [3,4,1,2,6,0,1,0,0,0,7,1,6,2]),
(boxLiteral [16,6,2,1,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes22 : items22.map Prod.fst = boxes58 := rfl
theorem checkedItems22 : items22.all (fun x => x.2.check (⟨58,⟨0,2,8,6⟩⟩ : Mode) x.1) = true := by decide +kernel
def items23 : List (GainBox × BoxDual) := [
(boxLiteral [6,5,2,2,1,1],.plain [0,0,0,0,1,0,0,0,1,0,1,0,1,0]),
(boxLiteral [7,4,4,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [7,5,2,1,1,1],.plain [4,0,0,0,8,0,1,0,3,3,4,6,8,0]),
(boxLiteral [7,6,1,1,1,1],.plain [2,2,0,0,8,0,1,0,3,1,8,2,10,0]),
(boxLiteral [8,4,4,2,0,0],.plain [4,0,0,0,8,0,1,0,3,7,0,6,8,0]),
(boxLiteral [8,5,2,2,1,0],.plain [2,2,0,0,8,0,1,0,3,1,8,2,7,3]),
(boxLiteral [8,5,3,1,1,0],.plain [4,0,0,0,8,0,1,0,3,3,4,6,5,3]),
(boxLiteral [8,6,3,2,0,0],.plain [4,2,0,0,8,0,1,0,3,1,6,4,10,0]),
(boxLiteral [8,8,4,0,0,0],.plain [4,2,0,0,8,0,1,0,4,0,6,14,0,0]),
(boxLiteral [16,3,2,2,1,1],.plain [5,0,3,0,8,0,1,0,0,6,10,0,8,0]),
(boxLiteral [16,3,3,1,1,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,2,6]),
(boxLiteral [16,3,3,2,0,0],.plain [7,0,3,0,8,0,1,0,0,7,0,9,8,0]),
(boxLiteral [16,4,4,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,3,1,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,9,8,0]),
(boxLiteral [16,5,5,0,0,0],.plain [7,0,3,0,8,0,1,0,0,6,1,17,0,0]),
(boxLiteral [16,6,1,1,1,0],.plain [5,2,3,0,8,0,1,0,0,4,5,5,4,6]),
(boxLiteral [16,6,2,1,0,0],.plain [7,2,3,0,8,0,1,0,0,4,3,7,10,0]),
(boxLiteral [16,8,2,0,0,0],.plain [5,4,1,2,6,0,1,0,0,0,5,3,8,0])
]
theorem itemBoxes23 : items23.map Prod.fst = boxes58 := rfl
theorem checkedItems23 : items23.all (fun x => x.2.check (⟨58,⟨0,3,6,7⟩⟩ : Mode) x.1) = true := by decide +kernel
end Erdos23SwitchSat.MinFive
