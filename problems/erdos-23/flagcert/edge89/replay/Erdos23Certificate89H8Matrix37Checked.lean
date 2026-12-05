import Erdos23Certificate89H8Matrix37Check000
import Erdos23Certificate89H8Matrix37Check004
import Erdos23Certificate89H8Matrix37Check008
import Erdos23Certificate89H8Matrix37Check012
import Erdos23Certificate89H8Matrix37Check016
import Erdos23Certificate89H8Matrix37Check020
import Erdos23Certificate89H8Matrix37Check024
import Erdos23Certificate89H8Matrix37Check028
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group37
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked37 : checkPreparedTable table37 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 32 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows37_24 j
  let j : Fin 4 := ⟨i.val - 28, by omega⟩
  have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows37_28 j

theorem indexed_eq37 (a b : ℕ) :
    indexed37 a b = Erd23Core.denseCoefficient 128 32 vectors37 ranks37 a b := by
  have eq : indexedCoefficient (d := 128) table37 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table37 rows vectors
      vectorsCorrect covers checked37,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

theorem fastGram_eq37 (B : Erd23Core.Matrix 8) : fastGram37 B = g37 B := by
  unfold fastGram37 g37
  rw [show indexed37 = Erd23Core.denseCoefficient 128 32 vectors37 ranks37
    from funext fun x => funext (indexed_eq37 x)]

end Erdos23Certificate89H8Core

