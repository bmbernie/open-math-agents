import Erdos23Certificate89H8Matrix51Check000
import Erdos23Certificate89H8Matrix51Check004
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group51
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked51 : checkPreparedTable table51 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 6 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows51_0 j
  let j : Fin 2 := ⟨i.val - 4, by omega⟩
  have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows51_4 j

theorem indexed_eq51 (a b : ℕ) :
    indexed51 a b = Erd23Core.denseCoefficient 32 6 vectors51 ranks51 a b := by
  have eq : indexedCoefficient (d := 32) table51 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table51 rows vectors
      vectorsCorrect covers checked51,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 32 a)) (Fin.ofNat 32 b)

theorem fastGram_eq51 (B : Erd23Core.Matrix 8) : fastGram51 B = g51 B := by
  unfold fastGram51 g51
  rw [show indexed51 = Erd23Core.denseCoefficient 32 6 vectors51 ranks51
    from funext fun x => funext (indexed_eq51 x)]

end Erdos23Certificate89H8Core

