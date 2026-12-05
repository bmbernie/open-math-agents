import WeightedSwitchUniformCover0
import WeightedSwitchUniformCover1
import WeightedSwitchUniformCover2
namespace Erdos23SwitchSat.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def items3 : List (GainBox × List ℕ) := [
(boxLiteral [5,3,2,1,1,1],[0,2,0,1,0,0,8,0,1,8,0,0,0,5,0,0,0,3,5,4,4,4,0]),
(boxLiteral [5,5,2,0,0,0],[0,2,0,0,0,0,8,0,1,7,0,0,0,5,0,0,0,3,5,4,4,5,0]),
(boxLiteral [6,3,2,2,0,0],[0,2,0,0,0,0,8,0,1,7,0,0,0,5,0,0,0,3,5,4,4,5,0]),
(boxLiteral [16,1,1,1,1,1],[0,4,0,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,7,9,0,0,0]),
(boxLiteral [16,3,2,1,0,0],[3,4,2,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,4,4,4,4,0]),
(boxLiteral [16,4,2,0,0,0],[3,4,1,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,4,4,5,3,0]),
(boxLiteral [16,5,1,0,0,0],[3,4,1,2,1,0,7,0,1,8,5,0,0,5,0,0,0,0,4,4,5,3,0])
]
theorem itemBoxes3 : items3.map Prod.fst = boxes60 := rfl
theorem checkedItems3 : items3.all (fun x => checkCombination (boxRows (⟨91,8,60⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items4 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,4,4,0,0]),
(boxLiteral [5,3,1,1,1,1],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,8,0,0,0]),
(boxLiteral [5,5,1,0,0,0],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,8,0,4,4,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,13,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,8,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,9,0,4,0,0]),
(boxLiteral [7,3,1,1,0,0],[0,2,0,0,0,0,8,0,1,12,0,0,0,5,0,0,0,3,5,4,4,0,0]),
(boxLiteral [7,4,1,0,0,0],[2,4,0,2,0,0,9,0,1,14,4,0,0,6,0,0,0,2,5,5,6,0,0]),
(boxLiteral [16,4,0,0,0,0],[3,4,1,2,1,0,7,0,1,11,5,0,0,5,0,0,0,0,4,4,5,0,0])
]
theorem itemBoxes4 : items4.map Prod.fst = boxes61 := rfl
theorem checkedItems4 : items4.all (fun x => checkCombination (boxRows (⟨91,8,61⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items5 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,16,0,0,0,5,0,0,0,3,5,4,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,16,0,0,0,5,0,0,0,3,5,4,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,16,0,0,0,5,0,0,0,3,5,4,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,2,0,0,0,0,8,0,1,16,0,0,0,5,0,0,0,3,5,4,0,0,0]),
(boxLiteral [16,2,0,0,0,0],[3,4,1,2,1,0,7,0,1,16,5,0,0,5,0,0,0,0,4,4,0,0,0])
]
theorem itemBoxes5 : items5.map Prod.fst = boxes62 := rfl
theorem checkedItems5 : items5.all (fun x => checkCombination (boxRows (⟨91,8,62⟩ : Mode) x.1) x.2) = true := by decide +kernel
end Erdos23SwitchSat.Uniform
