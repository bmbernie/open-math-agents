import Erdos23Certificate89H8Matrix30Check000
import Erdos23Certificate89H8Matrix30Check004
import Erdos23Certificate89H8Matrix30Check008
import Erdos23Certificate89H8Matrix30Check012
import Erdos23Certificate89H8Matrix30Check016
import Erdos23Certificate89H8Matrix30Check020
import Erdos23Certificate89H8Matrix30Check024
import Erdos23Certificate89H8Matrix30Check028
import Erdos23Certificate89H8Matrix30Check032
import Erdos23Certificate89H8Matrix30Check036
import Erdos23Certificate89H8Matrix30Check040
import Erdos23Certificate89H8Matrix30Check044
import Erdos23Certificate89H8Matrix30Check048
import Erdos23Certificate89H8Matrix30Check052
import Erdos23Certificate89H8Matrix30Check056
import Erdos23Certificate89H8Matrix30Check060
import Erdos23Certificate89H8Matrix30Check064
import Erdos23Certificate89H8Matrix30Check068
import Erdos23Certificate89H8Matrix30Check072
import Erdos23Certificate89H8Matrix30Check076
import Erdos23Certificate89H8Matrix30Check080
import Erdos23Certificate89H8Matrix30Check084
import Erdos23Certificate89H8Matrix30Check088
import Erdos23Certificate89H8Matrix30Check092
import Erdos23Certificate89H8Matrix30Check096
import Erdos23Certificate89H8Matrix30Check100
import Erdos23Certificate89H8Matrix30Check104
import Erdos23Certificate89H8Matrix30Check108
import FlagReplayCoreProof

namespace Erdos23Certificate89H8Core
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate89H8Group30
set_option maxHeartbeats 0
set_option maxRecDepth 18000

private theorem checked30 : checkPreparedTable table30 vectors = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 110 := i.isLt
  by_cases at4 : i.val < 4
  · let j : Fin 4 := ⟨i.val - 0, by omega⟩
    have eq : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_0 j
  by_cases at8 : i.val < 8
  · let j : Fin 4 := ⟨i.val - 4, by omega⟩
    have eq : j.val + 4 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_4 j
  by_cases at12 : i.val < 12
  · let j : Fin 4 := ⟨i.val - 8, by omega⟩
    have eq : j.val + 8 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_8 j
  by_cases at16 : i.val < 16
  · let j : Fin 4 := ⟨i.val - 12, by omega⟩
    have eq : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_12 j
  by_cases at20 : i.val < 20
  · let j : Fin 4 := ⟨i.val - 16, by omega⟩
    have eq : j.val + 16 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_16 j
  by_cases at24 : i.val < 24
  · let j : Fin 4 := ⟨i.val - 20, by omega⟩
    have eq : j.val + 20 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_20 j
  by_cases at28 : i.val < 28
  · let j : Fin 4 := ⟨i.val - 24, by omega⟩
    have eq : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_24 j
  by_cases at32 : i.val < 32
  · let j : Fin 4 := ⟨i.val - 28, by omega⟩
    have eq : j.val + 28 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_28 j
  by_cases at36 : i.val < 36
  · let j : Fin 4 := ⟨i.val - 32, by omega⟩
    have eq : j.val + 32 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_32 j
  by_cases at40 : i.val < 40
  · let j : Fin 4 := ⟨i.val - 36, by omega⟩
    have eq : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_36 j
  by_cases at44 : i.val < 44
  · let j : Fin 4 := ⟨i.val - 40, by omega⟩
    have eq : j.val + 40 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_40 j
  by_cases at48 : i.val < 48
  · let j : Fin 4 := ⟨i.val - 44, by omega⟩
    have eq : j.val + 44 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_44 j
  by_cases at52 : i.val < 52
  · let j : Fin 4 := ⟨i.val - 48, by omega⟩
    have eq : j.val + 48 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_48 j
  by_cases at56 : i.val < 56
  · let j : Fin 4 := ⟨i.val - 52, by omega⟩
    have eq : j.val + 52 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_52 j
  by_cases at60 : i.val < 60
  · let j : Fin 4 := ⟨i.val - 56, by omega⟩
    have eq : j.val + 56 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_56 j
  by_cases at64 : i.val < 64
  · let j : Fin 4 := ⟨i.val - 60, by omega⟩
    have eq : j.val + 60 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_60 j
  by_cases at68 : i.val < 68
  · let j : Fin 4 := ⟨i.val - 64, by omega⟩
    have eq : j.val + 64 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_64 j
  by_cases at72 : i.val < 72
  · let j : Fin 4 := ⟨i.val - 68, by omega⟩
    have eq : j.val + 68 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_68 j
  by_cases at76 : i.val < 76
  · let j : Fin 4 := ⟨i.val - 72, by omega⟩
    have eq : j.val + 72 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_72 j
  by_cases at80 : i.val < 80
  · let j : Fin 4 := ⟨i.val - 76, by omega⟩
    have eq : j.val + 76 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_76 j
  by_cases at84 : i.val < 84
  · let j : Fin 4 := ⟨i.val - 80, by omega⟩
    have eq : j.val + 80 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_80 j
  by_cases at88 : i.val < 88
  · let j : Fin 4 := ⟨i.val - 84, by omega⟩
    have eq : j.val + 84 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_84 j
  by_cases at92 : i.val < 92
  · let j : Fin 4 := ⟨i.val - 88, by omega⟩
    have eq : j.val + 88 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_88 j
  by_cases at96 : i.val < 96
  · let j : Fin 4 := ⟨i.val - 92, by omega⟩
    have eq : j.val + 92 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_92 j
  by_cases at100 : i.val < 100
  · let j : Fin 4 := ⟨i.val - 96, by omega⟩
    have eq : j.val + 96 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_96 j
  by_cases at104 : i.val < 104
  · let j : Fin 4 := ⟨i.val - 100, by omega⟩
    have eq : j.val + 100 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_100 j
  by_cases at108 : i.val < 108
  · let j : Fin 4 := ⟨i.val - 104, by omega⟩
    have eq : j.val + 104 = i.val := by dsimp [j] <;> omega
    simpa only [eq] using matrixRows30_104 j
  let j : Fin 2 := ⟨i.val - 108, by omega⟩
  have eq : j.val + 108 = i.val := by dsimp [j] <;> omega
  simpa only [eq] using matrixRows30_108 j

theorem indexed_eq30 (a b : ℕ) :
    indexed30 a b = Erd23Core.denseCoefficient 512 110 vectors30 ranks30 a b := by
  have eq : indexedCoefficient (d := 512) table30 ranks =
      vectorIndexedCoefficient codes vectors ranks := by
    rw [indexedCoefficient_eq _ _ ranksCorrect, checkPreparedTable_eq table30 rows vectors
      vectorsCorrect covers checked30,
      vectorIndexedCoefficient_eq codes rows vectors vectorsCorrect covers ranks ranksCorrect]
  exact congrFun (congrFun eq (Fin.ofNat 512 a)) (Fin.ofNat 512 b)

theorem fastGram_eq30 (B : Erd23Core.Matrix 8) : fastGram30 B = g30 B := by
  unfold fastGram30 g30
  rw [show indexed30 = Erd23Core.denseCoefficient 512 110 vectors30 ranks30
    from funext fun x => funext (indexed_eq30 x)]

end Erdos23Certificate89H8Core
