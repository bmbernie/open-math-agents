import TwoOutsideReplay

/-! Restrict root candidates by their possible degrees before evaluating flag scores. -/

namespace Erdos23Enumeration

open Finset

/-- Read adjacency from cached bit masks when repeatedly sampling a fixed graph. -/
def matrixFromRows (n : ℕ) (rows : Array ℕ) : AdjMatrix n :=
  fun i j => (rows[i.val]?.getD 0).testBit j.val

def packedMatrix (n word : ℕ) : AdjMatrix n :=
  matrixFromRows n (((List.range n).map fun i => encodeMask n (adj word i)).toArray)

theorem packedMatrix_eq (n word : ℕ) : packedMatrix n word = matrix n word := by
  funext i j
  simp [packedMatrix, matrixFromRows, matrix, testBit_encodeMask, i.isLt, j.isLt]

private def rootDegrees (A : AdjMatrix n) : Array ℕ :=
  (List.ofFn fun i => (List.ofFn fun j => if A i j then (1 : ℕ) else 0).sum).toArray

private theorem rootDegrees_get (A : AdjMatrix n) (i : Fin n) :
    (rootDegrees A)[i.val]?.getD 0 = degree A i := by
  simp [rootDegrees, degree, List.sum_ofFn, i.isLt]

def degreePrunedRoots (A : AdjMatrix h) (P : AdjMatrix k) : List (List (Fin h)) :=
  let hostDegrees := rootDegrees A
  let patternDegrees := rootDegrees P
  compactRootListsWith A P fun i x =>
    let low := patternDegrees[i.val]?.getD 0
    let d := hostDegrees[x.val]?.getD 0
    decide (low ≤ d ∧ d ≤ low + (h - k))

theorem degreePrunedRoots_eq (A : AdjMatrix h) (P : AdjMatrix k) :
    degreePrunedRoots A P = compactRootLists A k P := by
  unfold degreePrunedRoots
  apply compactRootListsWith_eq
  intro root matched i
  simp only [rootDegrees_get, decide_eq_true_eq]
  let R : Finset (Fin h) := univ.map root
  let weight (y : Fin h) : ℕ := if A (root i) y then 1 else 0
  have hR : R.card = k := by simp [R]
  have sumRoot : ∑ y ∈ R, weight y = degree P i := by
    rw [show R = univ.map root from rfl, sum_map]
    simp only [degree, weight, matched i]
  have sumRest : ∑ y ∈ Rᶜ, weight y ≤ h - k := by
    calc
      _ ≤ ∑ _y ∈ Rᶜ, (1 : ℕ) := sum_le_sum fun y _ => by
        cases hy : A (root i) y <;> simp [weight, hy]
      _ = h - k := by simp [card_compl, hR]
  have parts := sum_add_sum_compl (s := R) weight
  change (∑ y ∈ R, weight y) + (∑ y ∈ Rᶜ, weight y) = degree A (root i) at parts
  omega

@[instance_reducible] def degreePrunedRootSource
    (A : AdjMatrix h) (k word : ℕ) : RootSource A k word :=
  (⟨degreePrunedRoots A (packedMatrix k word), by rw [packedMatrix_eq, degreePrunedRoots_eq]⟩ :
    CompactRootTable A k word).source

def EvaluatedRootGroup.prunedPair {n k lo hi : ℕ} (word : ℕ)
    (rows : List (ℕ × PairScoredRow n k lo hi word)) :
    EvaluatedRootGroup n (k + 2) lo hi where
  group := (EvaluatedRootGroup.pairProfile word rows).group
  evaluate B _ :=
    let keys := (degreePrunedRoots B (packedMatrix k word)).map (twoOutsideKey B)
    aggregateByKey keys (fun key => (rows.map fun (w, row) => (w : ℤ) * row.evaluate key).sum)
  correct B roots := by
    rw [packedMatrix_eq, degreePrunedRoots_eq]
    exact (EvaluatedRootGroup.pairProfile word rows).correct B roots

end Erdos23Enumeration
