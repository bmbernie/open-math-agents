import Erdos23Certificate104To104MatrixRow16_0
import Erdos23Certificate104To104MatrixRow16_6
import Erdos23Certificate104To104MatrixRow16_12
import Erdos23Certificate104To104MatrixRow16_18
import Erdos23Certificate104To104MatrixRow16_24
import Erdos23Certificate104To104MatrixRow16_30
import Erdos23Certificate104To104MatrixRow17_0
import Erdos23Certificate104To104MatrixRow17_6
import Erdos23Certificate104To104MatrixRow17_12
import Erdos23Certificate104To104MatrixRow17_18
import Erdos23Certificate104To104MatrixRow17_24
import Erdos23Certificate104To104MatrixRow17_30
import Erdos23Certificate104To104MatrixRow17_36
import Erdos23Certificate104To104MatrixRow17_42
import Erdos23Certificate104To104MatrixRow17_48
import Erdos23Certificate104To104MatrixRow18_0
import Erdos23Certificate104To104MatrixRow18_6
import Erdos23Certificate104To104MatrixRow18_12
import Erdos23Certificate104To104MatrixRow18_18

namespace Erdos23Certificate104To104Matrices
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate104To104Vector
set_option maxRecDepth 12000
set_option maxHeartbeats 0

theorem verified16 : checkPreparedTable table16 vectors16 = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 32 := i.isLt
  by_cases h0 : i.val < 6
  · let j : Fin 6 := ⟨i.val - 0, by omega⟩
    have hj : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row16_0 j
  by_cases h6 : i.val < 12
  · let j : Fin 6 := ⟨i.val - 6, by omega⟩
    have hj : j.val + 6 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row16_6 j
  by_cases h12 : i.val < 18
  · let j : Fin 6 := ⟨i.val - 12, by omega⟩
    have hj : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row16_12 j
  by_cases h18 : i.val < 24
  · let j : Fin 6 := ⟨i.val - 18, by omega⟩
    have hj : j.val + 18 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row16_18 j
  by_cases h24 : i.val < 30
  · let j : Fin 6 := ⟨i.val - 24, by omega⟩
    have hj : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row16_24 j
  let j : Fin 2 := ⟨i.val - 30, by omega⟩
  have hj : j.val + 30 = i.val := by dsimp [j] <;> omega
  simpa only [hj] using row16_30 j

theorem coefficientEq16 : indexedCoefficient (d := 128) table16 ranks16 =
    vectorIndexedCoefficient codes16 vectors16 ranks16 := by
  rw [indexedCoefficient_eq table16 ranks16 ranksCorrect16,
    checkPreparedTable_eq table16 tables16 vectors16 vectorsCorrect16 covers16 verified16,
    vectorIndexedCoefficient_eq codes16 tables16 vectors16 vectorsCorrect16 covers16 ranks16 ranksCorrect16]

theorem verified17 : checkPreparedTable table17 vectors17 = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 50 := i.isLt
  by_cases h0 : i.val < 6
  · let j : Fin 6 := ⟨i.val - 0, by omega⟩
    have hj : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_0 j
  by_cases h6 : i.val < 12
  · let j : Fin 6 := ⟨i.val - 6, by omega⟩
    have hj : j.val + 6 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_6 j
  by_cases h12 : i.val < 18
  · let j : Fin 6 := ⟨i.val - 12, by omega⟩
    have hj : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_12 j
  by_cases h18 : i.val < 24
  · let j : Fin 6 := ⟨i.val - 18, by omega⟩
    have hj : j.val + 18 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_18 j
  by_cases h24 : i.val < 30
  · let j : Fin 6 := ⟨i.val - 24, by omega⟩
    have hj : j.val + 24 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_24 j
  by_cases h30 : i.val < 36
  · let j : Fin 6 := ⟨i.val - 30, by omega⟩
    have hj : j.val + 30 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_30 j
  by_cases h36 : i.val < 42
  · let j : Fin 6 := ⟨i.val - 36, by omega⟩
    have hj : j.val + 36 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_36 j
  by_cases h42 : i.val < 48
  · let j : Fin 6 := ⟨i.val - 42, by omega⟩
    have hj : j.val + 42 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row17_42 j
  let j : Fin 2 := ⟨i.val - 48, by omega⟩
  have hj : j.val + 48 = i.val := by dsimp [j] <;> omega
  simpa only [hj] using row17_48 j

theorem coefficientEq17 : indexedCoefficient (d := 128) table17 ranks17 =
    vectorIndexedCoefficient codes17 vectors17 ranks17 := by
  rw [indexedCoefficient_eq table17 ranks17 ranksCorrect17,
    checkPreparedTable_eq table17 tables17 vectors17 vectorsCorrect17 covers17 verified17,
    vectorIndexedCoefficient_eq codes17 tables17 vectors17 vectorsCorrect17 covers17 ranks17 ranksCorrect17]

theorem verified18 : checkPreparedTable table18 vectors18 = true := by
  apply checkedPreparedGramRows
  intro i
  have hi : i.val < 24 := i.isLt
  by_cases h0 : i.val < 6
  · let j : Fin 6 := ⟨i.val - 0, by omega⟩
    have hj : j.val + 0 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row18_0 j
  by_cases h6 : i.val < 12
  · let j : Fin 6 := ⟨i.val - 6, by omega⟩
    have hj : j.val + 6 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row18_6 j
  by_cases h12 : i.val < 18
  · let j : Fin 6 := ⟨i.val - 12, by omega⟩
    have hj : j.val + 12 = i.val := by dsimp [j] <;> omega
    simpa only [hj] using row18_12 j
  let j : Fin 6 := ⟨i.val - 18, by omega⟩
  have hj : j.val + 18 = i.val := by dsimp [j] <;> omega
  simpa only [hj] using row18_18 j

theorem coefficientEq18 : indexedCoefficient (d := 128) table18 ranks18 =
    vectorIndexedCoefficient codes18 vectors18 ranks18 := by
  rw [indexedCoefficient_eq table18 ranks18 ranksCorrect18,
    checkPreparedTable_eq table18 tables18 vectors18 vectorsCorrect18 covers18 verified18,
    vectorIndexedCoefficient_eq codes18 tables18 vectors18 vectorsCorrect18 covers18 ranks18 ranksCorrect18]

end Erdos23Certificate104To104Matrices
