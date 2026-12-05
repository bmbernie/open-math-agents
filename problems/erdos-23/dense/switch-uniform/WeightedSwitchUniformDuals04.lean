import WeightedSwitchUniformCover0
import WeightedSwitchUniformCover1
import WeightedSwitchUniformCover2
namespace Erdos23SwitchSat.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def items12 : List (GainBox × List ℕ) := [
(boxLiteral [5,3,2,1,1,1],[2,4,0,2,0,0,9,0,1,10,4,0,0,6,0,0,0,2,5,5,6,4,0]),
(boxLiteral [5,5,2,0,0,0],[4,6,2,2,0,0,10,0,1,11,8,0,0,7,0,0,0,3,3,6,6,7,0]),
(boxLiteral [6,3,2,2,0,0],[2,4,1,2,0,0,9,0,1,10,4,0,0,6,0,0,0,2,5,5,5,5,0]),
(boxLiteral [16,1,1,1,1,1],[0,4,0,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,7,9,0,0,0]),
(boxLiteral [16,3,2,1,0,0],[3,4,2,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,4,4,4,4,0]),
(boxLiteral [16,4,2,0,0,0],[3,4,1,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,4,4,8,0,0]),
(boxLiteral [16,5,1,0,0,0],[25,28,15,10,5,0,35,0,5,40,43,0,0,27,0,0,0,0,10,22,23,25,0])
]
theorem itemBoxes12 : items12.map Prod.fst = boxes60 := rfl
theorem checkedItems12 : items12.all (fun x => checkCombination (boxRows (⟨91,9,60⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items13 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,4,4,0,0]),
(boxLiteral [5,3,1,1,1,1],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,8,0,0,0]),
(boxLiteral [5,5,1,0,0,0],[4,6,2,2,0,0,10,0,1,18,8,0,0,7,0,0,0,6,0,6,6,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,4,1,2,0,0,9,0,1,15,4,0,0,6,0,0,0,2,15,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,4,1,2,0,0,9,0,1,15,4,0,0,6,0,0,0,2,7,8,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,4,1,2,0,0,9,0,1,15,4,0,0,6,0,0,0,2,10,0,5,0,0]),
(boxLiteral [7,3,1,1,0,0],[2,4,1,2,0,0,9,0,1,15,4,0,0,6,0,0,0,2,5,5,5,0,0]),
(boxLiteral [7,4,1,0,0,0],[2,4,0,2,0,0,9,0,1,14,4,0,0,6,0,0,0,2,5,5,6,0,0]),
(boxLiteral [16,4,0,0,0,0],[3,4,1,2,1,0,7,0,1,11,5,0,0,5,0,0,0,0,4,4,5,0,0])
]
theorem itemBoxes13 : items13.map Prod.fst = boxes61 := rfl
theorem checkedItems13 : items13.all (fun x => checkCombination (boxRows (⟨91,9,61⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items14 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,16,0,0,0,5,0,0,0,3,5,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,4,0,2,0,0,9,0,1,20,4,0,0,6,0,0,0,2,7,3,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,4,0,2,0,0,9,0,1,20,4,0,0,6,0,0,0,2,7,3,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,4,0,2,0,0,9,0,1,20,4,0,0,6,0,0,0,2,7,3,0,0,0]),
(boxLiteral [16,2,0,0,0,0],[3,4,1,2,1,0,7,0,1,16,5,0,0,5,0,0,0,0,4,4,0,0,0])
]
theorem itemBoxes14 : items14.map Prod.fst = boxes62 := rfl
theorem checkedItems14 : items14.all (fun x => checkCombination (boxRows (⟨91,9,62⟩ : Mode) x.1) x.2) = true := by decide +kernel
end Erdos23SwitchSat.Uniform
