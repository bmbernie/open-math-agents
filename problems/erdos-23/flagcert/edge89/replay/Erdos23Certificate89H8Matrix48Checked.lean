import Erdos23Certificate89H8Matrix48Check000
import Erdos23Certificate89H8Matrix48Check004
import Erdos23Certificate89H8Matrix48Check008
import Erdos23Certificate89H8Matrix48Check012
import Erdos23Certificate89H8Matrix48Check016
import Erdos23Certificate89H8Matrix48Check020
import Erdos23Certificate89H8Matrix48Check024
import Erdos23Certificate89H8Matrix48Check028
import Erdos23Certificate89H8Matrix48Check032
import Erdos23Certificate89H8Matrix48Check036
import Erdos23Certificate89H8Matrix48Check040
import Erdos23Certificate89H8Matrix48Check044
import Erdos23Certificate89H8Matrix48Check048
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group48
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked48 : checkPreparedTable table48 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 50 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_24 j
  by_cases at32 : i.val < 32
  · let j : Fin 4 := ⟨i.val - 28, by omega⟩
    have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_28 j
  by_cases at36 : i.val < 36
  · let j : Fin 4 := ⟨i.val - 32, by omega⟩
    have eq : j.val + 32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_32 j
  by_cases at40 : i.val < 40
  · let j : Fin 4 := ⟨i.val - 36, by omega⟩
    have eq : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_36 j
  by_cases at44 : i.val < 44
  · let j : Fin 4 := ⟨i.val - 40, by omega⟩
    have eq : j.val + 40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_40 j
  by_cases at48 : i.val < 48
  · let j : Fin 4 := ⟨i.val - 44, by omega⟩
    have eq : j.val + 44 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows48_44 j
  let j : Fin 2 := ⟨i.val - 48, by omega⟩
  have eq : j.val + 48 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows48_48 j

theorem indexed_eq48 (a b : ℕ) :
    indexed48 a b = Erd23Core.denseCoefficient 128 50 vectors48 ranks48 a b := by
  have eq : indexedCoefficient (d := 128) table48 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table48 rows vectors
      vectorsCorrect covers checked48,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

theorem fastGram_eq48 (B : Erd23Core.Matrix 8) : fastGram48 B = g48 B := by
  unfold fastGram48 g48
  rw [show indexed48 = Erd23Core.denseCoefficient 128 50 vectors48 ranks48
    from funext fun x => funext (indexed_eq48 x)]

end Erdos23Certificate89H8Core

