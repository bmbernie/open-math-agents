import FlagReplayCore
import FastOrbitMomentGroup
import DegreePrunedRootReplay
import ExecutableOrbitCoefficients
import Erdos23RegularEightPreparedTable

namespace Erdos23Enumeration

theorem core_matrix (n word : ℕ) : Erd23Core.matrix n word = matrix n word := rfl

theorem core_fromRows (n : ℕ) (rows : Array ℕ) : Erd23Core.fromRows n rows = matrixFromRows n rows := rfl

theorem core_twoKeys (A : AdjMatrix h) (root : List (Fin h)) :
    Erd23Core.twoKeys A root = compactMomentTwoKeys A root := rfl

theorem core_descFactorial (n k : ℕ) :
    Erd23Core.descFactorial n k = Nat.descFactorial n k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [Erd23Core.descFactorial, Nat.descFactorial_succ, ih]

theorem core_pairFactor (n h k r u : ℕ) :
    Erd23Core.pairFactor n h k r u = momentPairFactor n h k r u := by
  simp only [Erd23Core.pairFactor, core_descFactorial]
  rfl

private def evaluateWeightLeaf (value : α → ℤ) (table : List (α × ℤ)) : ℤ :=
  (table.map fun (key, weight) => weight * value key).sum

private theorem evaluateWeights_addKey [DecidableEq α] (value : α → ℤ)
    (key : α) (weight : ℤ) (table : List (α × ℤ)) :
    evaluateWeightLeaf value (Erd23Core.addWeight key weight table) =
      weight * value key + evaluateWeightLeaf value table := by
  induction table with
  | nil => simp [Erd23Core.addWeight, evaluateWeightLeaf]
  | cons entry tail ih =>
    obtain ⟨old, tally⟩ := entry
    by_cases he : old = key
    · subst old
      simp only [Erd23Core.addWeight, ↓reduceIte]
      change (tally + weight) * value key + evaluateWeightLeaf value tail =
        weight * value key + (tally * value key + evaluateWeightLeaf value tail)
      rw [Int.add_mul]
      ac_rfl
    · simp only [Erd23Core.addWeight, he, ↓reduceIte]
      change tally * value old + evaluateWeightLeaf value (Erd23Core.addWeight key weight tail) =
        weight * value key + (tally * value old + evaluateWeightLeaf value tail)
      rw [ih]
      ac_rfl

private theorem evaluateWeightTree_empty (value : α → ℤ) (d : ℕ) :
    Erd23Core.evaluateWeights value d (Erd23Core.emptyWeights α d) = 0 := by
  cases d <;> rfl

private theorem evaluateWeightTree_insert [DecidableEq α] (value : α → ℤ)
    (index : ℕ) (key : α) (weight : ℤ) (d : ℕ) (table : Erd23Core.KeyWeightTree α d) :
    Erd23Core.evaluateWeights value d (Erd23Core.insertWeight index key weight d table) =
      weight * value key + Erd23Core.evaluateWeights value d table := by
  induction d with
  | zero => exact evaluateWeights_addKey value key weight table
  | succ d ih =>
    change Option (Erd23Core.KeyWeightTree α d × Erd23Core.KeyWeightTree α d) at table
    cases table with
    | none =>
      cases b : index.testBit d <;>
        simp [Erd23Core.insertWeight, Erd23Core.evaluateWeights, b, ih, evaluateWeightTree_empty]
    | some pair =>
      obtain ⟨left, right⟩ := pair
      cases b : index.testBit d <;>
        simp only [Erd23Core.insertWeight, Erd23Core.evaluateWeights, Option.getD_some, b, Bool.false_eq_true,
          ↓reduceIte, ih] <;> ac_rfl

theorem weightedScore_asSum [DecidableEq α] (pairs : List (α × ℤ))
    (value : α → ℤ) (depth : ℕ) (index : α → ℕ) :
    Erd23Core.weightedScore pairs value depth index =
      (pairs.map fun p => p.2 * value p.1).sum := by
  have loop (xs : List (α × ℤ)) (table : Erd23Core.KeyWeightTree α depth) :
      Erd23Core.evaluateWeights value depth (xs.foldl
        (fun table (key, weight) => Erd23Core.insertWeight (index key) key weight depth table) table) =
        (xs.map fun p => p.2 * value p.1).sum + Erd23Core.evaluateWeights value depth table := by
    induction xs generalizing table with
    | nil => simp
    | cons p tail ih =>
      obtain ⟨key, weight⟩ := p
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, evaluateWeightTree_insert]
      ac_rfl
  simpa [Erd23Core.weightedScore, evaluateWeightTree_empty] using
    loop pairs (Erd23Core.emptyWeights α depth)


theorem core_weightedScore {α : Type} [DecidableEq α]
    (pairs : List (α × ℤ)) (value : α → ℤ) (depth : ℕ) (index : α → ℕ) :
    Erd23Core.weightedScore pairs value depth index =
      aggregateWeightedByIndex pairs value depth index := by
  rw [weightedScore_asSum, aggregateWeightedByIndex_eq]

theorem core_orbitCoeff (P : AdjMatrix k) (autos : List (List (Fin k)))
    (checked : autos = compactRootLists P k P) (coeff : ℕ → ℕ → ℤ) (a b : ℕ) :
    Erd23Core.orbitCoefficient autos coeff a b = listAveragedTwo P coeff a b := by
  subst autos
  rfl

theorem core_denseCoefficient (d : ℕ) [NeZero d] (codes : List ℕ)
    (vectors : Erdos23RegularEight.DenseMomentVectors) (ranks : Array ℕ) (a b : ℕ) :
    Erd23Core.denseCoefficient d codes.length vectors ranks a b =
      Erdos23RegularEight.vectorIndexedCoefficient codes vectors ranks (Fin.ofNat d a) (Fin.ofNat d b) := rfl

theorem core_orbitGram (n : ℕ) (B : AdjMatrix h) (P : AdjMatrix k)
    (autos : List (List (Fin k))) (checked : autos = compactRootLists P k P)
    (coeff : ℕ → ℕ → ℤ) :
    Erd23Core.orbitGram n B P autos coeff =
      fastOrbitBlock n B P (listAveragedTwo P coeff) := by
  unfold Erd23Core.orbitGram Erd23Core.orbitGramRoots fastOrbitBlock aggregateMomentTwoRootsIndexed
  simp only [core_fastRepresentatives, core_descFactorial, core_weightedScore,
    core_pairFactor, core_twoKeys, core_orbitCoeff P autos checked]

theorem core_orbitGroupScore {n h lo hi k d : ℕ} [NeZero d] (word : ℕ)
    (fit : k + 4 ≤ h) (bound : FlagCodeBound k 2 d) (rows : MomentBlockRows)
    (codes : List ℕ) (vectors : Erdos23RegularEight.DenseMomentVectors) (ranks : Array ℕ)
    (checked : Erdos23RegularEight.vectorIndexedCoefficient (d := d) codes vectors ranks = momentCoefficient rows)
    (B : AdjMatrix h) (roots : RootSource B k word) (symmetry : Symmetric B)
    (autos : List (List (Fin k))) (autosOK : autos = compactRootLists (matrix k word) k (matrix k word)) :
    (EvaluatedRootGroup.fastOrbitMomentTwo (n := n) (lo := lo) (hi := hi) word fit bound rows
      (Erdos23RegularEight.vectorIndexedCoefficient codes vectors ranks) checked).evaluate B roots =
      Erd23Core.orbitGram n B (Erd23Core.matrix k word) autos
        (Erd23Core.denseCoefficient d codes.length vectors ranks) := by
  let _ : Decidable (Symmetric B) := inferInstanceAs (Decidable (∀ x y, B x y = B y x))
  change fastOrbitMomentTwoExec _ _ _ _ _ = _
  simp only [fastOrbitMomentTwoExec, if_pos symmetry, core_matrix,
    core_orbitGram n B (matrix k word) autos autosOK]
  rfl

end Erdos23Enumeration


