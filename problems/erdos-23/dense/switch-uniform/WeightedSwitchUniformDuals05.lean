import WeightedSwitchUniformCover0
import WeightedSwitchUniformCover1
import WeightedSwitchUniformCover2
namespace Erdos23SwitchSat.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def items15 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[5,8,1,4,0,0,16,0,2,27,9,0,0,11,0,0,0,2,9,0,0,0,18]),
(boxLiteral [16,2,0,0,0,0],[3,4,1,2,1,0,7,0,1,20,5,0,0,5,0,0,0,0,4,0,0,0,0])
]
theorem itemBoxes15 : items15.map Prod.fst = boxes63 := rfl
theorem checkedItems15 : items15.all (fun x => checkCombination (boxRows (⟨91,9,63⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items16 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,2,0,0,0,0,8,0,1,18,0,0,0,5,0,0,0,3,0,0,0,0,7]),
(boxLiteral [16,2,0,0,0,0],[0,4,0,2,1,0,7,0,1,24,5,0,0,5,0,0,0,0,0,0,0,0,0])
]
theorem itemBoxes16 : items16.map Prod.fst = boxes64 := rfl
theorem checkedItems16 : items16.all (fun x => checkCombination (boxRows (⟨91,9,64⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items17 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [16,2,0,0,0,0],[0,0,0,0,0,0,8,0,1,8,0,0,0,5,0,0,0,0,0,13,0,0,7])
]
theorem itemBoxes17 : items17.map Prod.fst = boxes65 := rfl
theorem checkedItems17 : items17.all (fun x => checkCombination (boxRows (⟨91,9,65⟩ : Mode) x.1) x.2) = true := by decide +kernel
end Erdos23SwitchSat.Uniform
