import FlagReplayCoreProof
import IntegerProfileGapReplay

namespace Erdos23Enumeration

def proofKey (key : Erd23Core.OutsideKey) : TwoOutsideKey :=
  ⟨key.left,key.right,key.forward,key.backward⟩

theorem core_key (B : AdjMatrix h) (root : List (Fin h)) :
    proofKey (Erd23Core.outsideKey B root) = twoOutsideKey B root := by
  have out : Erd23Core.outside root = compactOutside root := rfl
  unfold Erd23Core.outsideKey twoOutsideKey
  rw [out]
  generalize compactOutside root = outer
  cases outer with
  | nil => rfl
  | cons x xs => cases xs <;> rfl

private theorem core_degreePrunedRoots (A : AdjMatrix h) (P : AdjMatrix k) :
    Erd23Core.prunedRoots A P = degreePrunedRoots A P := core_rootsWith A P _

theorem core_pairScore {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n k lo hi word)) (B : AdjMatrix (k + 2))
    (rootSource : RootSource B k word) (data : List (ℕ × (Erd23Core.OutsideKey → ℤ)))
    (checked : rows.map (fun (w,row) => (w, fun key => row.evaluate (proofKey key))) = data) :
    (EvaluatedRootGroup.prunedPair word rows).evaluate B rootSource =
      Erd23Core.pairScore B (Erd23Core.matrix k word) data := by
  rw [← checked]
  simp only [EvaluatedRootGroup.prunedPair, aggregateByKey_eq, packedMatrix_eq, List.map_map,
    Erd23Core.pairScore, Erd23Core.pairScoreFromRoots, core_matrix, weightedScore_asSum, core_degreePrunedRoots]
  simp only [Function.comp_def, one_mul, core_key]

theorem core_cutPair {n k lo hi word : ℕ} (a b c : ℕ) :
    (fun key => (PairScoredRow.ofCut (n := n) (k := k) (lo := lo) (hi := hi) word a b c).evaluate
      (proofKey key)) = Erd23Core.cutPair n (Erd23Core.matrix k word) a b c := rfl

theorem core_lowerPair {n k lo hi word : ℕ} :
    (fun key => (PairScoredRow.ofLower (n := n) (k := k) (lo := lo) (hi := hi) word).evaluate
      (proofKey key)) = Erd23Core.edgePair n (Erd23Core.matrix k word) 1 (2 * lo) := rfl

theorem core_upperPair {n k lo hi word : ℕ} :
    (fun key => (PairScoredRow.ofUpper (n := n) (k := k) (lo := lo) (hi := hi) word).evaluate
      (proofKey key)) = Erd23Core.edgePair n (Erd23Core.matrix k word) (-1) (-(2 * hi)) := rfl

theorem core_gapPair {n k lo hi word : ℕ} (offset : ℤ) (c : ℕ → ℤ) :
    (fun key => (PairScoredRow.ofIntegerProfileGap (n := n) (k := k) (lo := lo) (hi := hi)
      word offset c).evaluate (proofKey key)) = Erd23Core.gapPair n k offset c := rfl

theorem core_momentPair {n k lo hi word : ℕ} (entries : List (ℕ × ℤ)) :
    (fun key => (PairScoredRow.ofMoment (n := n) (k := k) (lo := lo) (hi := hi) word entries).evaluate
      (proofKey key)) = Erd23Core.momentPair n k entries := by
  funext key
  simp only [PairScoredRow.ofMoment, profileScore, Erd23Core.momentPair, core_pairFactor]
  rfl

end Erdos23Enumeration


