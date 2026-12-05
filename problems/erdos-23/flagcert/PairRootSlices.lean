import DegreePrunedRootReplay

/-! Evaluate a two-outside group in slices indexed by the first root vertex. -/

namespace Erdos23Enumeration

open Finset

def pairScoreSlice {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n (k + 1) lo hi word))
    (B : AdjMatrix (k + 3)) (pivot : Fin (k + 3)) : ℤ :=
  let keys := (compactRootListsFromRestricted B (packedMatrix (k + 1) word) pivot).map
    (twoOutsideKey B)
  aggregateByKey keys fun key => (rows.map fun (w, row) => (w : ℤ) * row.evaluate key).sum

private theorem sum_head_slices (roots : List (List (Fin h)))
    (nonempty : ∀ root ∈ roots, root ≠ []) (f : List (Fin h) → ℤ) :
    (∑ pivot : Fin h, (((roots.filter fun root => root.head? == some pivot)).map f).sum) =
      (roots.map f).sum := by
  induction roots with
  | nil => simp
  | cons root tail ih =>
    obtain ⟨a, as, rfl⟩ := List.exists_cons_of_ne_nil (nonempty root (List.mem_cons_self ..))
    have keep (pivot : Fin h) :
        ((((a :: as) :: tail).filter fun root => root.head? == some pivot).map f).sum =
          (if pivot = a then f (a :: as) else 0) +
            ((tail.filter fun root => root.head? == some pivot).map f).sum := by
      by_cases eq : pivot = a <;> simp [eq, Ne.symm]
    simp_rw [keep]
    rw [sum_add_distrib, ih fun r hr => nonempty r (List.mem_cons_of_mem _ hr)]
    simp

theorem sum_pairScoreSlice {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n (k + 1) lo hi word)) (B : AdjMatrix (k + 3))
    (source : RootSource B (k + 1) word) :
    (∑ pivot, pairScoreSlice word rows B pivot) =
      (EvaluatedRootGroup.prunedPair (k := k + 1) word rows).evaluate B source := by
  simp only [pairScoreSlice, packedMatrix_eq, compactRootListsFromRestricted_eq,
    compactRootListsFrom_eq, aggregateByKey_eq, List.map_map, Function.comp_def,
    EvaluatedRootGroup.prunedPair, degreePrunedRoots_eq]
  apply sum_head_slices
  intro root mem empty
  obtain ⟨e, _, hr⟩ := (mem_compactRootLists B (matrix (k + 1) word) root).mp mem
  have len := congrArg List.length (hr.trans empty)
  simp at len

end Erdos23Enumeration
