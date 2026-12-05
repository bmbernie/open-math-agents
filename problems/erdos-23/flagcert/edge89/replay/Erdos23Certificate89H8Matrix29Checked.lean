import Erdos23Certificate89H8Matrix29Check000
import Erdos23Certificate89H8Matrix29Check004
import Erdos23Certificate89H8Matrix29Check008
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group29
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked29 : checkPreparedTable table29 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 12 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows29_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows29_4 j
  let j : Fin 4 := ⟨i.val - 8, by omega⟩
  have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows29_8 j

theorem indexed_eq29 (a b : ℕ) :
    indexed29 a b = Erd23Core.denseCoefficient 128 12 vectors29 ranks29 a b := by
  have eq : indexedCoefficient (d := 128) table29 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table29 rows vectors
      vectorsCorrect covers checked29,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

theorem fastGram_eq29 (B : Erd23Core.Matrix 8) : fastGram29 B = g29 B := by
  unfold fastGram29 g29
  rw [show indexed29 = Erd23Core.denseCoefficient 128 12 vectors29 ranks29
    from funext fun x => funext (indexed_eq29 x)]

end Erdos23Certificate89H8Core

