import FlagReplayCorePair
import PairRootSlices

namespace Erdos23Enumeration

open Finset

theorem core_edgeTerm (A : AdjMatrix h) (root : List (Fin h)) (P : AdjMatrix k)
    (sign R threshold : ℤ) :
    Erd23Core.edgeTerm A root P sign R threshold = compactEdgeTerm A root P sign R threshold :=
  rfl

theorem core_oneMomentTerm (n : ℕ) (A : AdjMatrix h) (root : List (Fin h))
    (entries : List (ℕ × ℤ)) :
    Erd23Core.oneMomentTerm n A root entries = compactMomentOneTerm n A root
      (fun a b => (entries.lookup a).getD 0 * (entries.lookup b).getD 0) := by
  unfold Erd23Core.oneMomentTerm compactMomentOneTerm
  simp only [core_pairFactor, List.map_map, Function.comp_def]
  rfl

theorem core_plainScore {n h lo hi k word : ℕ} (rows : RowsAtRoot n h lo hi k word)
    (A : AdjMatrix h) (roots : RootSource A k word)
    (data : List (ℕ × (List (Fin h) → ℤ)))
    (checked : ∀ r : Fin k ↪ Fin h,
      (rows.map fun (w, row) =>
        let left := h - (row.1.rootOrder + row.1.outerOrder)
        (w : ℤ) * (left.descFactorial left : ℤ) *
          row.1.evaluateAt A (row.2.1.symm ▸ r)).sum =
      (data.map fun (w, row) =>
        let left := h - (k + 2)
        (w : ℤ) * (left.descFactorial left : ℤ) * row (List.ofFn r)).sum) :
    (EvaluatedRootGroup.plain ⟨k, word, rows⟩).evaluate A roots =
      Erd23Core.plainScore A (Erd23Core.matrix k word) data := by
  unfold Erd23Core.plainScore
  have pruned : Erd23Core.prunedRoots A (matrix k word) = compactRootLists A k (matrix k word) := by
    rw [← degreePrunedRoots_eq]
    exact core_rootsWith A (matrix k word) _
  rw [core_matrix, pruned, sum_compactRootLists]
  have instances : roots = matchingFintype A k (matrix k word) := Subsingleton.elim _ _
  subst roots
  simp only [EvaluatedRootGroup.plain, cachedGroupedScoreExec, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  apply sum_congr rfl
  intro r _
  simp only [core_descFactorial]
  refine Eq.trans ?_ (checked r.1)
  congr 1

theorem core_pairScorePinned {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n (k + 1) lo hi word)) (B : AdjMatrix (k + 3))
    (data : List (ℕ × (Erd23Core.OutsideKey → ℤ))) (pivot : Fin (k + 3))
    (checked : rows.map (fun (w,row) => (w, fun key => row.evaluate (proofKey key))) = data) :
    pairScoreSlice word rows B pivot =
      Erd23Core.pairScorePinned B (Erd23Core.matrix (k + 1) word) data pivot := by
  rw [← checked]
  simp only [pairScoreSlice, aggregateByKey_eq, packedMatrix_eq, List.map_map,
    Erd23Core.pairScorePinned, Erd23Core.pairScoreFromRoots, core_matrix, weightedScore_asSum,
    core_pinnedRoots, Function.comp_def, one_mul, core_key]

end Erdos23Enumeration



