import RootedGraphRows

/-! Share one root enumeration among all rows with the same labeled pattern. -/

namespace Erdos23Enumeration

open Finset

abbrev RowsAtRoot (n h lo hi k word : ℕ) :=
  List (ℕ × {row : RootedGraphRow n h lo hi // row.rootOrder = k ∧ row.word = word})

structure RootedRowGroup (n h lo hi : ℕ) where
  rootOrder : ℕ
  word : ℕ
  rows : RowsAtRoot n h lo hi rootOrder word

def RootedRowGroup.plainRows {n h lo hi : ℕ} (group : RootedRowGroup n h lo hi) :
    List (ℕ × RootedGraphRow n h lo hi) :=
  group.rows.map fun (w, row) => (w, row.1)

private def evalAtRoot {n h lo hi k word : ℕ}
    (entry : ℕ × {row : RootedGraphRow n h lo hi // row.rootOrder = k ∧ row.word = word})
    (B : AdjMatrix h) (e : Fin k ↪ Fin h) : ℤ :=
  let (weight, supported) := entry
  let row := supported.1
  let leftover := h - (row.rootOrder + row.outerOrder)
  (weight : ℤ) * (leftover.descFactorial leftover : ℤ) *
    row.evaluateAt B (supported.2.1.symm ▸ e)

private def evalRootRows {n h lo hi k word : ℕ} (rows : RowsAtRoot n h lo hi k word)
    (B : AdjMatrix h) : ℤ :=
  (@univ _ (matchingFintype B k (fun i j => adj word i.val j.val))).sum fun root =>
    (rows.map fun row => evalAtRoot row B root.1).sum

private theorem evalRootRows_eq {n h lo hi k word : ℕ}
    (rows : RowsAtRoot n h lo hi k word) (B : AdjMatrix h) :
    evalRootRows rows B = rootedScoreExec (rows.map fun (w, row) => (w, row.1)) B := by
  induction rows with
  | nil => simp [evalRootRows, rootedScoreExec]
  | cons entry rows ih =>
    simp only [evalRootRows, List.map_cons, List.sum_cons, sum_add_distrib] at ih ⊢
    rw [ih]
    rcases entry with ⟨weight, row, hk, hw⟩
    subst k
    subst word
    simp only [rootedScoreExec, List.map_cons, List.sum_cons]
    congr 1
    simp only [evalAtRoot, RootedGraphRow.evaluate, mul_sum]

/-- Compute the same certificate score, enumerating each rooted pattern once. -/
def groupedScoreExec {n h lo hi : ℕ} (groups : List (RootedRowGroup n h lo hi))
    (B : AdjMatrix h) : ℤ :=
  (groups.map fun group => evalRootRows group.rows B).sum

/-- A group supplied with a shared enumeration of its roots. -/
abbrev CachedRootGroup (B : AdjMatrix h) (n lo hi : ℕ) :=
  Σ group : RootedRowGroup n h lo hi, RootSource B group.rootOrder group.word

def cachedGroupedScoreExec {n h lo hi : ℕ} (B : AdjMatrix h)
    (groups : List (CachedRootGroup B n lo hi)) : ℤ :=
  (groups.map fun ⟨group, roots⟩ =>
    (@univ _ roots).sum fun root => (group.rows.map fun row => evalAtRoot row B root.1).sum).sum

/-- Restrict a row group's score to roots whose first vertex is specified. -/
def RootedRowGroup.firstVertexScore {n h lo hi : ℕ} (group : RootedRowGroup n h lo hi)
    (B : AdjMatrix h) (roots : RootSource B group.rootOrder group.word)
    (nonempty : 0 < group.rootOrder) (first : Fin h) : ℤ :=
  ((@univ _ roots).filter (fun root => root.1 ⟨0, nonempty⟩ = first)).sum fun root =>
    (group.rows.map fun row => evalAtRoot row B root.1).sum

theorem RootedRowGroup.sum_firstVertexScore {n h lo hi : ℕ}
    (group : RootedRowGroup n h lo hi) (B : AdjMatrix h)
    (roots : RootSource B group.rootOrder group.word) (nonempty : 0 < group.rootOrder) :
    (∑ first, group.firstVertexScore B roots nonempty first) =
      cachedGroupedScoreExec B [⟨group, roots⟩] := by
  simp only [firstVertexScore, cachedGroupedScoreExec, List.map_cons, List.map_nil,
    List.sum_cons, List.sum_nil, add_zero]
  exact sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _

theorem cachedGroupedScoreExec_eq {n h lo hi : ℕ} (B : AdjMatrix h)
    (groups : List (CachedRootGroup B n lo hi)) :
    cachedGroupedScoreExec B groups = groupedScoreExec (groups.map Sigma.fst) B := by
  induction groups with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨group, roots⟩ := p
    simp only [cachedGroupedScoreExec, groupedScoreExec, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]
    congr 1
    unfold evalRootRows
    exact congrArg (fun inst => (@univ _ inst).sum fun e =>
      (group.rows.map fun row => evalAtRoot row B e.1).sum)
      (Subsingleton.elim roots (matchingFintype B group.rootOrder (matrix _ group.word)))

theorem groupedScoreExec_eq {n h lo hi : ℕ} (groups : List (RootedRowGroup n h lo hi))
    (B : AdjMatrix h) : groupedScoreExec groups B =
      certifiedScore ((groups.flatMap RootedRowGroup.plainRows).map fun (w, row) => (w, row.graphRow)) B := by
  rw [← rootedScoreExec_eq]
  induction groups with
  | nil => rfl
  | cons g gs ih =>
    simp only [groupedScoreExec, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih, List.flatMap_cons, evalRootRows_eq]
    simp only [rootedScoreExec, RootedRowGroup.plainRows, List.map_append, List.sum_append]

/-- An edgeless host has the same labeled sample for every embedding. -/
def certifiedEmptyScore {n h lo hi : ℕ} (rows : List (ℕ × GraphRow n h lo hi)) : ℤ :=
  (h.descFactorial h : ℤ) * (rows.map fun (w, row) => (w : ℤ) * row.raw (matrix row.order 0)).sum

theorem certifiedEmptyScore_eq {n h lo hi : ℕ} (rows : List (ℕ × GraphRow n h lo hi)) :
    certifiedEmptyScore rows = certifiedScore rows (matrix h 0) := by
  have emptySample {a b : ℕ} (p : Fin a ↪ Fin b) : sample (matrix b 0) p = matrix a 0 := by
    funext i j
    simp [sample, matrix, adj]
  unfold certifiedEmptyScore certifiedScore averageNumerator
  simp only [emptySample, GraphRow.score, hostLift, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin]

end Erdos23Enumeration
