import WeightedSwitchUniformCover0
import WeightedSwitchUniformCover1
import WeightedSwitchUniformCover2
namespace Erdos23SwitchSat.Uniform
set_option maxRecDepth 100000
set_option maxHeartbeats 0
def items6 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,20,0,0,0,5,0,0,0,3,5,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,2,0,0,0,0,8,0,1,13,0,0,0,5,0,0,0,3,5,0,0,0,7]),
(boxLiteral [16,2,0,0,0,0],[3,4,1,2,1,0,7,0,1,20,5,0,0,5,0,0,0,0,4,0,0,0,0])
]
theorem itemBoxes6 : items6.map Prod.fst = boxes63 := rfl
theorem checkedItems6 : items6.all (fun x => checkCombination (boxRows (⟨91,8,63⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items7 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,2,0,0,0,0,8,0,1,25,0,0,0,5,0,0,0,3,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,2,0,0,0,0,8,0,1,18,0,0,0,5,0,0,0,3,0,0,0,0,7]),
(boxLiteral [16,2,0,0,0,0],[0,4,0,2,1,0,7,0,1,24,5,0,0,5,0,0,0,0,0,0,0,0,0])
]
theorem itemBoxes7 : items7.map Prod.fst = boxes64 := rfl
theorem checkedItems7 : items7.all (fun x => checkCombination (boxRows (⟨91,8,64⟩ : Mode) x.1) x.2) = true := by decide +kernel
def items8 : List (GainBox × List ℕ) := [
(boxLiteral [5,2,2,1,1,1],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [6,2,2,2,0,0],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [7,1,1,1,1,1],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [7,2,2,1,0,0],[0,0,0,0,0,0,8,0,1,28,0,0,0,5,0,0,0,0,0,0,0,0,0]),
(boxLiteral [16,2,0,0,0,0],[0,0,0,0,0,0,8,0,1,8,0,0,0,5,0,0,0,0,0,13,0,0,7])
]
theorem itemBoxes8 : items8.map Prod.fst = boxes65 := rfl
theorem checkedItems8 : items8.all (fun x => checkCombination (boxRows (⟨91,8,65⟩ : Mode) x.1) x.2) = true := by decide +kernel
end Erdos23SwitchSat.Uniform
