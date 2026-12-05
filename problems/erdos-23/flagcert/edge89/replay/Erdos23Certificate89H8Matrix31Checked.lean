import Erdos23Certificate89H8Matrix31Check000
import Erdos23Certificate89H8Matrix31Check004
import Erdos23Certificate89H8Matrix31Check008
import Erdos23Certificate89H8Matrix31Check012
import Erdos23Certificate89H8Matrix31Check016
import Erdos23Certificate89H8Matrix31Check020
import Erdos23Certificate89H8Matrix31Check024
import Erdos23Certificate89H8Matrix31Check028
import Erdos23Certificate89H8Matrix31Check032
import Erdos23Certificate89H8Matrix31Check036
import Erdos23Certificate89H8Matrix31Check040
import Erdos23Certificate89H8Matrix31Check044
import Erdos23Certificate89H8Matrix31Check048
import Erdos23Certificate89H8Matrix31Check052
import Erdos23Certificate89H8Matrix31Check056
import Erdos23Certificate89H8Matrix31Check060
import Erdos23Certificate89H8Matrix31Check064
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group31
set_option linter.unusedTactic false
set_option linter.unnecessarySeqFocus false
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked31 : checkPreparedTable table31 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 67 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_24 j
  by_cases at32 : i.val < 32
  · let j : Fin 4 := ⟨i.val - 28, by omega⟩
    have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_28 j
  by_cases at36 : i.val < 36
  · let j : Fin 4 := ⟨i.val - 32, by omega⟩
    have eq : j.val + 32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_32 j
  by_cases at40 : i.val < 40
  · let j : Fin 4 := ⟨i.val - 36, by omega⟩
    have eq : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_36 j
  by_cases at44 : i.val < 44
  · let j : Fin 4 := ⟨i.val - 40, by omega⟩
    have eq : j.val + 40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_40 j
  by_cases at48 : i.val < 48
  · let j : Fin 4 := ⟨i.val - 44, by omega⟩
    have eq : j.val + 44 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_44 j
  by_cases at52 : i.val < 52
  · let j : Fin 4 := ⟨i.val - 48, by omega⟩
    have eq : j.val + 48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_48 j
  by_cases at56 : i.val < 56
  · let j : Fin 4 := ⟨i.val - 52, by omega⟩
    have eq : j.val + 52 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_52 j
  by_cases at60 : i.val < 60
  · let j : Fin 4 := ⟨i.val - 56, by omega⟩
    have eq : j.val + 56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_56 j
  by_cases at64 : i.val < 64
  · let j : Fin 4 := ⟨i.val - 60, by omega⟩
    have eq : j.val + 60 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows31_60 j
  let j : Fin 3 := ⟨i.val - 64, by omega⟩
  have eq : j.val + 64 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows31_64 j

theorem indexed_eq31 (a b : ℕ) :
    indexed31 a b = Erd23Core.denseCoefficient 512 67 vectors31 ranks31 a b := by
  have eq : indexedCoefficient (d := 512) table31 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table31 rows vectors
      vectorsCorrect covers checked31,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 512 a)) (Fin.ofNat 512 b)

theorem fastGram_eq31 (B : Erd23Core.Matrix 8) : fastGram31 B = g31 B := by
  unfold fastGram31 g31
  rw [show indexed31 = Erd23Core.denseCoefficient 512 67 vectors31 ranks31
    from funext fun x => funext (indexed_eq31 x)]

end Erdos23Certificate89H8Core

