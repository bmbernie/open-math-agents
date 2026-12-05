import Erdos23Certificate104To104MatrixProof
import Erdos23Certificate104To104Indexed

namespace Erdos23Certificate104To104MatrixIndexed
open Erdos23Enumeration Erdos23RegularEight Erdos23Certificate104To104Vector Erdos23Certificate104To104Matrices Erdos23Certificate104To104VectorCounted
set_option maxRecDepth 12000
set_option maxHeartbeats 0

def coefficient16 (a b : ℕ) : ℤ :=
  indexedCoefficient table16 ranks16 (Fin.ofNat 128 a) (Fin.ofNat 128 b)

theorem coefficientNatEq16 : coefficient16 = Erdos23Certificate104To104IndexedGroup16.coefficient := by
  funext a b
  exact congrFun (congrFun coefficientEq16 (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

def matrixGroup16 : EvaluatedRootGroup 25 7 104 104 where
  group := Erdos23Certificate104To104IndexedGroup16.group.group
  evaluate B roots :=
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x1)
      (listAveragedTwo (matrix 3 0x1) coefficient16)
    else Erdos23Certificate104To104IndexedGroup16.group.evaluate B roots
  correct B roots := by
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x1)
      (listAveragedTwo (matrix 3 0x1) coefficient16)
      else Erdos23Certificate104To104IndexedGroup16.group.evaluate B roots) = _
    by_cases hs : Symmetric B
    · rw [if_pos hs, coefficientNatEq16]
      have good := Erdos23Certificate104To104IndexedGroup16.group.correct B roots
      change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x1)
        (listAveragedTwo (matrix 3 0x1) Erdos23Certificate104To104IndexedGroup16.coefficient)
        else Erdos23Certificate104To104Vector.group16.evaluate B roots) = _ at good
      simpa only [if_pos hs] using good
    · rw [if_neg hs]
      exact Erdos23Certificate104To104IndexedGroup16.group.correct B roots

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

def coefficient18 (a b : ℕ) : ℤ :=
  indexedCoefficient table18 ranks18 (Fin.ofNat 128 a) (Fin.ofNat 128 b)

theorem coefficientNatEq18 : coefficient18 = Erdos23Certificate104To104IndexedGroup18.coefficient := by
  funext a b
  exact congrFun (congrFun coefficientEq18 (Fin.ofNat 128 a)) (Fin.ofNat 128 b)

def matrixGroup18 : EvaluatedRootGroup 25 7 104 104 where
  group := Erdos23Certificate104To104IndexedGroup18.group.group
  evaluate B roots :=
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x3)
      (listAveragedTwo (matrix 3 0x3) coefficient18)
    else Erdos23Certificate104To104IndexedGroup18.group.evaluate B roots
  correct B roots := by
    let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
    change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x3)
      (listAveragedTwo (matrix 3 0x3) coefficient18)
      else Erdos23Certificate104To104IndexedGroup18.group.evaluate B roots) = _
    by_cases hs : Symmetric B
    · rw [if_pos hs, coefficientNatEq18]
      have good := Erdos23Certificate104To104IndexedGroup18.group.correct B roots
      change (if Symmetric B then aggregateMomentTwoOrbitBlockIndexed 25 B (matrix 3 0x3)
        (listAveragedTwo (matrix 3 0x3) Erdos23Certificate104To104IndexedGroup18.coefficient)
        else Erdos23Certificate104To104Vector.group18.evaluate B roots) = _ at good
      simpa only [if_pos hs] using good
    · rw [if_neg hs]
      exact Erdos23Certificate104To104IndexedGroup18.group.correct B roots

def matrixCache (B : AdjMatrix 7) : List (EvaluatedRootCache B 25 104 104) :=
  [⟨Erdos23Certificate104To104VectorCounted.group0, compactRootSource B 4 0x1⟩, ⟨Erdos23Certificate104To104VectorCounted.group1, compactRootSource B 4 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group2, compactRootSource B 4 0xd⟩, ⟨Erdos23Certificate104To104VectorCounted.group3, compactRootSource B 5 0x0⟩, ⟨Erdos23Certificate104To104VectorCounted.group4, compactRootSource B 5 0x1⟩, ⟨Erdos23Certificate104To104VectorCounted.group5, compactRootSource B 5 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group6, compactRootSource B 5 0xb⟩, ⟨Erdos23Certificate104To104VectorCounted.group7, compactRootSource B 5 0x4c⟩, ⟨Erdos23Certificate104To104VectorCounted.group8, compactRootSource B 5 0x1e⟩, ⟨Erdos23Certificate104To104VectorCounted.group9, compactRootSource B 5 0x4b⟩, ⟨Erdos23Certificate104To104VectorCounted.group10, compactRootSource B 5 0x4d⟩, ⟨Erdos23Certificate104To104VectorCounted.group11, compactRootSource B 5 0x56⟩, ⟨Erdos23Certificate104To104VectorCounted.group12, compactRootSource B 5 0xec⟩, ⟨Erdos23Certificate104To104VectorCounted.group13, compactRootSource B 5 0xde⟩, ⟨Erdos23Certificate104To104VectorCounted.group14, compactRootSource B 5 0xc⟩, ⟨Erdos23Certificate104To104VectorCounted.group15, compactRootSource B 5 0xd⟩, ⟨matrixGroup16, compactRootSource B 3 0x1⟩, ⟨matrixGroup17, compactRootSource B 3 0x0⟩, ⟨matrixGroup18, compactRootSource B 3 0x3⟩, ⟨Erdos23Certificate104To104VectorCounted.group19, compactRootSource B 5 0x5e⟩]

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

end Erdos23Certificate104To104MatrixIndexed
