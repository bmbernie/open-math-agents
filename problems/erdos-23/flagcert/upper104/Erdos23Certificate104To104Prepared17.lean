import Erdos23Certificate104To104MatrixRow17_0
import Erdos23Certificate104To104MatrixRow17_6
import Erdos23Certificate104To104MatrixRow17_12
import Erdos23Certificate104To104MatrixRow17_18
import Erdos23Certificate104To104MatrixRow17_24
import Erdos23Certificate104To104MatrixRow17_30
import Erdos23Certificate104To104MatrixRow17_36
import Erdos23Certificate104To104MatrixRow17_42
import Erdos23Certificate104To104MatrixRow17_48
import Erdos23Certificate104To104Indexed

namespace Erdos23Certificate104To104Prepared17

open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate104To104Vector Erdos23Certificate104To104Matrices Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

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

def coefficient17 (a b : ℕ) : ℤ :=
  indexedCoefficient table17 ranks17 (Fin.ofNat 128 a) (Fin.ofNat 128 b)

theorem coefficientNatEq17 : coefficient17 = Erdos23Certificate104To104IndexedGroup17.coefficient := by
  funext a b
  exact congrFun (congrFun coefficientEq17 (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

def matrixGroup17 : EvaluatedRootGroup 25 7 104 104 where
  group := Erdos23Certificate104To104IndexedGroup17.group.group
  evaluate B roots :=
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x0)
      (listAveragedTwo (matrix 3 0x0) coefficient17)
    else Erdos23Certificate104To104IndexedGroup17.group.evaluate B roots
  correct B roots := by
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x0)
      (listAveragedTwo (matrix 3 0x0) coefficient17)
      else Erdos23Certificate104To104IndexedGroup17.group.evaluate B roots) = _
    by_cases hs : Symmetric B
    · rw [if_pos hs, coefficientNatEq17]
      have good := Erdos23Certificate104To104IndexedGroup17.group.correct B roots
      change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x0)
        (listAveragedTwo (matrix 3 0x0) Erdos23Certificate104To104IndexedGroup17.coefficient)
        else Erdos23Certificate104To104Vector.group17.evaluate B roots) = _ at good
      simpa only [if_pos hs] using good
    · rw [if_neg hs]
      exact Erdos23Certificate104To104IndexedGroup17.group.correct B roots

def matrixCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 104 104) :=
  [⟨Erdos23Certificate104To104VectorCounted.group0, compactRootSource B 4 0x1⟩, ⟨Erdos23Certificate104To104VectorCounted.group1, compactRootSource B 4 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group2, compactRootSource B 4 0xd⟩, ⟨Erdos23Certificate104To104VectorCounted.group3, compactRootSource B 5 0x0⟩, ⟨Erdos23Certificate104To104VectorCounted.group4, compactRootSource B 5 0x1⟩, ⟨Erdos23Certificate104To104VectorCounted.group5, compactRootSource B 5 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group6, compactRootSource B 5 0xb⟩, ⟨Erdos23Certificate104To104VectorCounted.group7, compactRootSource B 5 0x4c⟩, ⟨Erdos23Certificate104To104VectorCounted.group8, compactRootSource B 5 0x1e⟩, ⟨Erdos23Certificate104To104VectorCounted.group9, compactRootSource B 5 0x4b⟩, ⟨Erdos23Certificate104To104VectorCounted.group10, compactRootSource B 5 0x4d⟩, ⟨Erdos23Certificate104To104VectorCounted.group11, compactRootSource B 5 0x56⟩, ⟨Erdos23Certificate104To104VectorCounted.group12, compactRootSource B 5 0xec⟩, ⟨Erdos23Certificate104To104VectorCounted.group13, compactRootSource B 5 0xde⟩, ⟨Erdos23Certificate104To104VectorCounted.group14, compactRootSource B 5 0xc⟩, ⟨Erdos23Certificate104To104VectorCounted.group15, compactRootSource B 5 0xd⟩, ⟨Erdos23Certificate104To104IndexedGroup16.group, compactRootSource B 3 0x1⟩, ⟨matrixGroup17, compactRootSource B 3 0x0⟩, ⟨Erdos23Certificate104To104IndexedGroup18.group, compactRootSource B 3 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group19, compactRootSource B 5 0x5e⟩]

private theorem matrixGroupData (B : AdjMatrix 7) :
    ((matrixCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 104 104)) =
      ((Erdos23Certificate104To104Indexed.indexedCache B).map fun ⟨g, roots⟩ => (⟨g.group, roots⟩ : CachedRootGroup B 25 104 104)) :=
  rfl

def matrixScore (word : ℕ) : ℤ := evaluateWithCache (matrix 7 word) (matrixCache (matrix 7 word))

theorem matrixScore_eq (word : ℕ) : matrixScore word = Erdos23Certificate104To104VectorCounted.computedScore word := by
  rw [← Erdos23Certificate104To104Indexed.indexedScore_eq]
  simp only [matrixScore, Erdos23Certificate104To104Indexed.indexedScore, evaluateWithCache_eq, matrixGroupData]

def scoreMatrixChunk (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((matrixCache B).drop (3 * i)).take 3)

def scoreMatrixOne (word i : ℕ) : ℤ :=
  let B := matrix 7 word
  evaluateWithCache B (((matrixCache B).drop i).take 1)

theorem scoreMatrixChunk_eq (word i : ℕ) : scoreMatrixChunk word i = scoreChunk word i := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedChunk_eq]
  simp only [scoreMatrixChunk, Erdos23Certificate104To104Indexed.scoreIndexedChunk, evaluateWithCache_eq,
    List.map_take, List.map_drop, matrixGroupData]

theorem scoreMatrixOne_eq (word i : ℕ) : scoreMatrixOne word i = scoreOne word i := by
  rw [← Erdos23Certificate104To104Indexed.scoreIndexedOne_eq]
  simp only [scoreMatrixOne, Erdos23Certificate104To104Indexed.scoreIndexedOne, evaluateWithCache_eq,
    List.map_take, List.map_drop, matrixGroupData]

private def padded (word : ℕ) : AdjMatrix 7 :=
  fun i j => word.testBit (7 * i.val + j.val)

def valid (word padding : ℕ) : Bool :=
  (List.finRange 7).all fun i => (List.finRange 7).all fun j =>
    padded padding i j == matrix 7 word i j

private theorem padded_eq (word padding : ℕ) (h : valid word padding = true) :
    padded padding = matrix 7 word := by
  funext i j
  have hi := List.all_eq_true.mp h i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

def scorePaddedChunk (padding i : ℕ) : ℤ :=
  evaluateWithCache (padded padding) (((matrixCache (padded padding)).drop (3 * i)).take 3)

theorem scorePaddedChunk_eq (word padding i : ℕ) (h : valid word padding = true) :
    scorePaddedChunk padding i = scoreChunk word i := by
  rw [scorePaddedChunk, padded_eq _ _ h]
  exact scoreMatrixChunk_eq word i

end Erdos23Certificate104To104Prepared17
