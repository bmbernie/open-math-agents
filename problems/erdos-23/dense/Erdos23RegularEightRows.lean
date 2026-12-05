import GroupedGraphRows
import FlagHosts8

/-! Transfer additional rooted degree rows for the 8-regular case of Erdős #23. -/

namespace Erdos23RegularEight

open Erdos23Enumeration Erdos23Finite Finset
open scoped BigOperators

structure DegreeRow where
  rootOrder : ℕ
  fits : rootOrder + 1 ≤ 8
  word : ℕ
  vertices : List (Fin rootOrder)
  sign : ℤ

def DegreeRow.constant (row : DegreeRow) : ℤ :=
  row.sign * (8 * row.vertices.length)

def DegreeRow.contribution (row : DegreeRow) (p : Fin row.rootOrder → Bool) : ℤ :=
  -(row.sign * (row.vertices.map fun i => if p i then (1 : ℤ) else 0).sum)

def DegreeRow.raw (row : DegreeRow) : AdjMatrix (row.rootOrder + 1) → ℤ :=
  conditionedLinear 25 (rootMatches row.word) row.constant row.contribution

private theorem rootDegree {k : ℕ} (A : AdjMatrix 25) (root : Fin k ↪ Fin 25)
    (i : Fin k) :
    (∑ x, if rootProfile A root x i then (1 : ℤ) else 0) = degree A (root i) := by
  unfold degree rootProfile
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro x _
  cases A (root i) x <;> rfl

theorem DegreeRow.raw_nonnegative (row : DegreeRow) (A : AdjMatrix 25)
    (regular : ∀ x, degree A x = 8) :
    0 ≤ ∑ e : Fin (row.rootOrder + 1) ↪ Fin 25, row.raw (sample A e) := by
  apply sum_conditionedLinear_nonneg
  intro root _
  have vertices (xs : List (Fin row.rootOrder)) :
      (∑ x, (xs.map fun i => if rootProfile A root x i then (1 : ℤ) else 0).sum) =
        8 * (xs.length : ℤ) := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      simp only [List.map_cons, List.sum_cons, sum_add_distrib, rootDegree, regular,
        Nat.cast_ofNat, ih, List.length_cons, Nat.cast_add, Nat.cast_one]
      ring
  simp only [DegreeRow.constant, DegreeRow.contribution, sum_neg_distrib, ← mul_sum, vertices]
  omega

def DegreeRow.hostScore (row : DegreeRow) : AdjMatrix 8 → ℤ :=
  hostLift (Fin.castLEEmb row.fits) row.raw

theorem DegreeRow.hostScore_nonnegative (row : DegreeRow) (A : AdjMatrix 25)
    (regular : ∀ x, degree A x = 8) :
    0 ≤ ∑ e : Fin 8 ↪ Fin 25, row.hostScore (sample A e) :=
  sum_hostLift_nonneg A _ _ (row.raw_nonnegative A regular)

noncomputable def degreeScore (rows : List (ℕ × DegreeRow)) : AdjMatrix 8 → ℤ :=
  averageNumerator (fun B => (rows.map fun (w, r) => (w : ℤ) * r.hostScore B).sum)

def DegreeRow.evaluate (row : DegreeRow) (B : AdjMatrix 8) : ℤ :=
  rootedSumSamples B (fun i j => adj row.word i.val j.val) row.raw

def degreeScoreExec (rows : List (ℕ × DegreeRow)) (B : AdjMatrix 8) : ℤ :=
  (rows.map fun (w, row) =>
    let t := 8 - (row.rootOrder + 1)
    (w : ℤ) * (t.descFactorial t : ℤ) * row.evaluate B).sum

theorem degreeScoreExec_eq (rows : List (ℕ × DegreeRow)) (B : AdjMatrix 8) :
    degreeScoreExec rows B = degreeScore rows B := by
  induction rows with
  | nil => simp [degreeScoreExec, degreeScore, averageNumerator]
  | cons p ps ih =>
    obtain ⟨w, row⟩ := p
    have hz (C : AdjMatrix (row.rootOrder + 1))
        (hc : ¬ rootMatches row.word (sample C (Fin.castAddEmb 1))) : row.raw C = 0 := by
      simp [DegreeRow.raw, conditionedLinear, hc]
    have hv := rootedSumSamples_eq B (fun (i j : Fin row.rootOrder) => adj row.word i.val j.val)
      row.raw hz
    simp only [degreeScoreExec, degreeScore, averageNumerator, List.map_cons, List.sum_cons,
      sum_add_distrib, ← mul_sum, DegreeRow.evaluate] at ih ⊢
    rw [← ih, hv, sumSamples_eq, DegreeRow.hostScore, sum_hostLift, ← mul_assoc]

/-- On the edgeless host every embedding gives the same matrix. -/
def emptyDegreeScore (rows : List (ℕ × DegreeRow)) : ℤ :=
  (Nat.factorial 8 : ℤ) * (rows.map fun (w, r) => (w : ℤ) * r.raw (matrix (r.rootOrder + 1) 0)).sum

theorem emptyDegreeScore_eq (rows : List (ℕ × DegreeRow)) :
    emptyDegreeScore rows = degreeScore rows (matrix 8 0) := by
  have emptySample {a b : ℕ} (p : Fin a ↪ Fin b) : sample (matrix b 0) p = matrix a 0 := by
    funext i j
    simp [sample, matrix, adj]
  unfold emptyDegreeScore degreeScore averageNumerator
  simp only [emptySample, DegreeRow.hostScore, hostLift, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_embedding_eq, Fintype.card_fin, Nat.descFactorial_self]

theorem emptyScore_eq (rows : List (RootedRowGroup 25 8 100 100))
    (regularRows : List (ℕ × DegreeRow)) :
    certifiedEmptyScore ((rows.flatMap RootedRowGroup.plainRows).map
      fun (w, row) => (w, row.graphRow)) + emptyDegreeScore regularRows =
    groupedScoreExec rows (matrix 8 0) + degreeScoreExec regularRows (matrix 8 0) := by
  rw [certifiedEmptyScore_eq, emptyDegreeScore_eq, groupedScoreExec_eq, degreeScoreExec_eq]
theorem certificate_eliminates (A : AdjMatrix 25) (bad : CutObstruction 25 100 100 A)
    (regular : ∀ x, degree A x = 8)
    (rows : List (RootedRowGroup 25 8 100 100))
    (regularRows : List (ℕ × DegreeRow))
    (checks : ∀ word ∈ FlagHosts8.masks8.toList,
      groupedScoreExec rows (matrix 8 word) +
        degreeScoreExec regularRows (matrix 8 word) < 0) : False := by
  let base := ((rows.flatMap RootedRowGroup.plainRows).map
    fun (w, row) => (w, row.graphRow))
  have checks' (word : ℕ) (member : word ∈ FlagHosts8.masks8.toList) :
      certifiedScore base (matrix 8 word) + degreeScore regularRows (matrix 8 word) < 0 := by
    rw [← degreeScoreExec_eq]
    rw [← groupedScoreExec_eq]
    exact checks word member
  refine contradiction_of_sample_scores (by decide) bad.symmetric bad.loopless bad.triangleFree
    FlagHosts8.covered8 (fun B => certifiedScore base B + degreeScore regularRows B) ?_ checks' ?_
  · intro B p
    exact congrArg₂ (· + ·) (averageNumerator_relabel _ B p) (averageNumerator_relabel _ B p)
  rw [sum_add_distrib]
  apply add_nonneg
  · apply sum_averageNumerator_nonnegative
    have h := sum_weighted_scores A (base.map fun (w, row) => (w, row.score)) (by
      intro r hr
      obtain ⟨⟨w, row⟩, _, rfl⟩ := List.mem_map.1 hr
      exact row.score_nonnegative A bad)
    simpa only [List.map_map, Function.comp_def] using h
  · apply sum_averageNumerator_nonnegative
    have h := sum_weighted_scores A (regularRows.map fun (w, row) => (w, row.hostScore)) (by
      intro r hr
      obtain ⟨⟨w, row⟩, _, rfl⟩ := List.mem_map.1 hr
      exact row.hostScore_nonnegative A regular)
    simpa only [List.map_map, Function.comp_def] using h

end Erdos23RegularEight







