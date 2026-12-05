import Erdos23Certificate89H8Matrix21Check000
import Erdos23Certificate89H8Matrix21Check004
import Erdos23Certificate89H8Matrix21Check008
import Erdos23Certificate89H8Matrix21Check012
import Erdos23Certificate89H8Matrix21Check016
import Erdos23Certificate89H8Matrix21Check020
import Erdos23Certificate89H8Matrix21Check024
import Erdos23Certificate89H8Matrix21Check028
import Erdos23Certificate89H8Matrix21Check032
import Erdos23Certificate89H8Matrix21Check036
import Erdos23Certificate89H8Matrix21Check040
import Erdos23Certificate89H8Matrix21Check044
import Erdos23Certificate89H8Matrix21Check048
import Erdos23Certificate89H8Matrix21Check052
import Erdos23Certificate89H8Matrix21Check056
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group21
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked21 : checkPreparedTable table21 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 57 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_24 j
  by_cases at32 : i.val < 32
  · let j : Fin 4 := ⟨i.val - 28, by omega⟩
    have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_28 j
  by_cases at36 : i.val < 36
  · let j : Fin 4 := ⟨i.val - 32, by omega⟩
    have eq : j.val + 32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_32 j
  by_cases at40 : i.val < 40
  · let j : Fin 4 := ⟨i.val - 36, by omega⟩
    have eq : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_36 j
  by_cases at44 : i.val < 44
  · let j : Fin 4 := ⟨i.val - 40, by omega⟩
    have eq : j.val + 40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_40 j
  by_cases at48 : i.val < 48
  · let j : Fin 4 := ⟨i.val - 44, by omega⟩
    have eq : j.val + 44 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_44 j
  by_cases at52 : i.val < 52
  · let j : Fin 4 := ⟨i.val - 48, by omega⟩
    have eq : j.val + 48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_48 j
  by_cases at56 : i.val < 56
  · let j : Fin 4 := ⟨i.val - 52, by omega⟩
    have eq : j.val + 52 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows21_52 j
  let j : Fin 1 := ⟨i.val - 56, by omega⟩
  have eq : j.val + 56 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows21_56 j

theorem indexed_eq21 (a b : ℕ) :
    indexed21 a b = Erd23Core.denseCoefficient 512 57 vectors21 ranks21 a b := by
  have eq : indexedCoefficient (d := 512) table21 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table21 rows vectors
      vectorsCorrect covers checked21,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 512 a)) (Fin.ofNat 512 b)

theorem fastGram_eq21 (B : Erd23Core.Matrix 8) : fastGram21 B = g21 B := by
  unfold fastGram21 g21
  rw [show indexed21 = Erd23Core.denseCoefficient 512 57 vectors21 ranks21
    from funext fun x => funext (indexed_eq21 x)]

end Erdos23Certificate89H8Core

