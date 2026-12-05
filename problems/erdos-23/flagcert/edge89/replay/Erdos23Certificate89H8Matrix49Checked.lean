import Erdos23Certificate89H8Matrix49Check000
import Erdos23Certificate89H8Matrix49Check004
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group49
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked49 : checkPreparedTable table49 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 8 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows49_0 j
  let j : Fin 4 := ⟨i.val - 4, by omega⟩
  have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows49_4 j

theorem indexed_eq49 (a b : ℕ) :
    indexed49 a b = Erd23Core.denseCoefficient 32 8 vectors49 ranks49 a b := by
  have eq : indexedCoefficient (d := 32) table49 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table49 rows vectors
      vectorsCorrect covers checked49,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 32 a)) (Fin.ofNat 32 b)

theorem fastGram_eq49 (B : Erd23Core.Matrix 8) : fastGram49 B = g49 B := by
  unfold fastGram49 g49
  rw [show indexed49 = Erd23Core.denseCoefficient 32 8 vectors49 ranks49
    from funext fun x => funext (indexed_eq49 x)]

end Erdos23Certificate89H8Core

