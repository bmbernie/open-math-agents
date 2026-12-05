import DegreePrunedRootReplay
import PinnedRootedSum

/-! Use the degree of each candidate to speed up matching a pinned pattern. -/

namespace Erdos23Enumeration

open Finset

private theorem degrees_get (A : AdjMatrix n) (i : Fin n) :
    (Erd23Core.degrees A)[i.val]?.getD 0 = degree A i := by
  simp [Erd23Core.degrees, degree, List.sum_ofFn, i.isLt]

private theorem degree_range {A : AdjMatrix h} {P : AdjMatrix k} {e : Fin k ↪ Fin h}
    (matched : Matches A P e) (i : Fin k) :
    degree P i ≤ degree A (e i) ∧ degree A (e i) ≤ degree P i + (h - k) := by
  let R : Finset (Fin h) := univ.map e
  let weight (x : Fin h) : ℕ := if A (e i) x then 1 else 0
  have hR : R.card = k := by simp [R]
  have sumRoot : ∑ x ∈ R, weight x = degree P i := by
    rw [show R = univ.map e from rfl, sum_map]
    simp only [degree, weight, matched i]
  have sumRest : ∑ x ∈ Rᶜ, weight x ≤ h - k := by
    calc
      _ ≤ ∑ _ ∈ Rᶜ, (1 : ℕ) := sum_le_sum fun x _ => by cases hx : A (e i) x <;> simp [weight, hx]
      _ = h - k := by simp [card_compl, hR]
  have parts := sum_add_sum_compl (s := R) weight
  change (∑ x ∈ R, weight x) + ∑ x ∈ Rᶜ, weight x = degree A (e i) at parts
  omega

/-- The root order and ordering of the returned embeddings agree with the
ordinary pinned search. -/
def pinnedDegreePrunedRoots (A : AdjMatrix h) (word : ℕ) (k : ℕ) (pivot : Fin h) :
    List (List (Fin h)) :=
  let P := packedMatrix (k + 1) word
  let hostDegrees := Erd23Core.degrees A
  let patternDegrees := Erd23Core.degrees P
  pinnedRootsWith A P pivot fun i x =>
    let lower := patternDegrees[i.succ.val]?.getD 0
    let actual := hostDegrees[x.val]?.getD 0
    decide (lower ≤ actual ∧ actual ≤ lower + (h - (k + 1)))

theorem pinnedDegreePrunedRoots_eq (A : AdjMatrix h) (word k : ℕ) (pivot : Fin h) :
    pinnedDegreePrunedRoots A word k pivot = pinnedCompactRootLists A (matrix (k + 1) word) pivot := by
  simp only [pinnedDegreePrunedRoots, packedMatrix_eq, pinnedCompactRootLists]
  apply pinnedRootsWith_eq
  intro e matched _ i
  simp only [degrees_get, decide_eq_true_eq]
  exact degree_range matched i.succ

/-- Read a constant adjacency matrix from a rectangular bit layout. -/
def paddedMatrix (n word : ℕ) : AdjMatrix n :=
  fun i j => word.testBit (n * i.val + j.val)

def checkPaddedMatrix (n word padded : ℕ) : Bool :=
  (List.finRange n).all fun i => (List.finRange n).all fun j =>
    paddedMatrix n padded i j == matrix n word i j

theorem paddedMatrix_eq {n word padded : ℕ} (checked : checkPaddedMatrix n word padded = true) :
    paddedMatrix n padded = matrix n word := by
  funext i j
  have hi := List.all_eq_true.mp checked i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

end Erdos23Enumeration
