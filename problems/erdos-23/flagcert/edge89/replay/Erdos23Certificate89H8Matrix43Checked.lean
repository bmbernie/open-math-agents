import Erdos23Certificate89H8Matrix43Check000
import Erdos23Certificate89H8Matrix43Check004
import Erdos23Certificate89H8Matrix43Check008
import Erdos23Certificate89H8Matrix43Check012
import Erdos23Certificate89H8Matrix43Check016
import Erdos23Certificate89H8Matrix43Check020
import Erdos23Certificate89H8Matrix43Check024
import Erdos23Certificate89H8Matrix43Check028
import Erdos23Certificate89H8Matrix43Check032
import Erdos23Certificate89H8Matrix43Check036
import Erdos23Certificate89H8Matrix43Check040
import Erdos23Certificate89H8Matrix43Check044
import Erdos23Certificate89H8Matrix43Check048
import Erdos23Certificate89H8Matrix43Check052
import Erdos23Certificate89H8Matrix43Check056
import Erdos23Certificate89H8Matrix43Check060
import Erdos23Certificate89H8Matrix43Check064
import Erdos23Certificate89H8Matrix43Check068
import Erdos23Certificate89H8Matrix43Check072
import Erdos23Certificate89H8Matrix43Check076
import Erdos23Certificate89H8Matrix43Check080
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group43
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked43 : checkPreparedTable table43 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 81 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_24 j
  by_cases at32 : i.val < 32
  · let j : Fin 4 := ⟨i.val - 28, by omega⟩
    have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_28 j
  by_cases at36 : i.val < 36
  · let j : Fin 4 := ⟨i.val - 32, by omega⟩
    have eq : j.val + 32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_32 j
  by_cases at40 : i.val < 40
  · let j : Fin 4 := ⟨i.val - 36, by omega⟩
    have eq : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_36 j
  by_cases at44 : i.val < 44
  · let j : Fin 4 := ⟨i.val - 40, by omega⟩
    have eq : j.val + 40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_40 j
  by_cases at48 : i.val < 48
  · let j : Fin 4 := ⟨i.val - 44, by omega⟩
    have eq : j.val + 44 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_44 j
  by_cases at52 : i.val < 52
  · let j : Fin 4 := ⟨i.val - 48, by omega⟩
    have eq : j.val + 48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_48 j
  by_cases at56 : i.val < 56
  · let j : Fin 4 := ⟨i.val - 52, by omega⟩
    have eq : j.val + 52 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_52 j
  by_cases at60 : i.val < 60
  · let j : Fin 4 := ⟨i.val - 56, by omega⟩
    have eq : j.val + 56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_56 j
  by_cases at64 : i.val < 64
  · let j : Fin 4 := ⟨i.val - 60, by omega⟩
    have eq : j.val + 60 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_60 j
  by_cases at68 : i.val < 68
  · let j : Fin 4 := ⟨i.val - 64, by omega⟩
    have eq : j.val + 64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_64 j
  by_cases at72 : i.val < 72
  · let j : Fin 4 := ⟨i.val - 68, by omega⟩
    have eq : j.val + 68 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_68 j
  by_cases at76 : i.val < 76
  · let j : Fin 4 := ⟨i.val - 72, by omega⟩
    have eq : j.val + 72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_72 j
  by_cases at80 : i.val < 80
  · let j : Fin 4 := ⟨i.val - 76, by omega⟩
    have eq : j.val + 76 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows43_76 j
  let j : Fin 1 := ⟨i.val - 80, by omega⟩
  have eq : j.val + 80 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows43_80 j

theorem indexed_eq43 (a b : ℕ) :
    indexed43 a b = Erd23Core.denseCoefficient 512 81 vectors43 ranks43 a b := by
  have eq : indexedCoefficient (d := 512) table43 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table43 rows vectors
      vectorsCorrect covers checked43,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 512 a)) (Fin.ofNat 512 b)

theorem fastGram_eq43 (B : Erd23Core.Matrix 8) : fastGram43 B = g43 B := by
  unfold fastGram43 g43
  rw [show indexed43 = Erd23Core.denseCoefficient 512 81 vectors43 ranks43
    from funext fun x => funext (indexed_eq43 x)]

end Erdos23Certificate89H8Core
