import FiniteHostFlags
import FastEmbedding

/-! Assemble finite flag inequalities into an integer certificate on sampled graphs. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

structure CutObstruction (n lo hi : ℕ) (A : AdjMatrix n) : Prop where
  symmetric : Symmetric A
  loopless : Loopless A
  triangleFree : TriangleFree A
  edgeLower : 2 * lo ≤ orderedEdges A
  edgeUpper : orderedEdges A ≤ 2 * hi
  degreeUpper : ∀ i, degree A i ≤ 11
  edgeDegreeUpper : ∀ i j, A i j = true → degree A i + degree A j ≤ 19
  cutLower : ∀ c : Fin n → Bool, (52 : ℤ) ≤
    ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0

structure GraphRow (n h lo hi : ℕ) where
  order : ℕ
  fits : order ≤ h
  raw : AdjMatrix order → ℤ
  nonnegative (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ e : Fin order ↪ Fin n, raw (sample A e)

def GraphRow.score {n h lo hi : ℕ} (row : GraphRow n h lo hi) : AdjMatrix h → ℤ :=
  hostLift (Fin.castLEEmb row.fits) row.raw

theorem GraphRow.score_nonnegative {n h lo hi : ℕ} (row : GraphRow n h lo hi)
    (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ e : Fin h ↪ Fin n, row.score (sample A e) :=
  sum_hostLift_nonneg A _ _ (row.nonnegative A bad)

def rootMatches {k : ℕ} (word : ℕ) (B : AdjMatrix k) : Prop :=
  ∀ i j, B i j = adj word i.val j.val

instance {k : ℕ} (word : ℕ) (B : AdjMatrix k) : Decidable (rootMatches word B) := by
  unfold rootMatches
  infer_instance

private theorem sum_adjWeight {n : ℕ} (A : AdjMatrix n) (sign : ℤ) :
    (∑ i, ∑ j, adjWeight A sign i j) = sign * (orderedEdges A : ℤ) := by
  unfold orderedEdges degree
  simp_rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hij : A i j <;> simp [adjWeight, hij]

def GraphRow.ofLower {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    GraphRow n h lo hi where
  order := k + 2
  fits := fit
  raw := conditionedEdges n (rootMatches word) 1 (2 * lo)
  nonnegative A bad := by
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_adjWeight, one_mul]
    exact_mod_cast bad.edgeLower

def GraphRow.ofUpper {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    GraphRow n h lo hi where
  order := k + 2
  fits := fit
  raw := conditionedEdges n (rootMatches word) (-1) (-(2 * hi))
  nonnegative A bad := by
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_adjWeight, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast bad.edgeUpper

def GraphRow.ofDegree {n h lo hi k : ℕ} (fit : k + 1 ≤ h) (word : ℕ) (i : Fin k) :
    GraphRow n h lo hi where
  order := k + 1
  fits := fit
  raw := conditionedLinear n (rootMatches word) 11 (fun p => -(if p i then (1 : ℤ) else 0))
  nonnegative A bad :=
    sum_conditionedDegreeUpper_nonneg A (rootMatches word) i 11 bad.degreeUpper

def GraphRow.ofAdjacentDegree {n h lo hi k : ℕ} (fit : k + 1 ≤ h)
    (word : ℕ) (i j : Fin k) (edge : adj word i.val j.val = true) : GraphRow n h lo hi where
  order := k + 1
  fits := fit
  raw := conditionedLinear n (rootMatches word) 19
    (fun p => -((if p i then (1 : ℤ) else 0) + (if p j then (1 : ℤ) else 0)))
  nonnegative A bad :=
    sum_conditionedEdgeDegreeUpper_nonneg A (rootMatches word) i j 19
      (fun _ matchRoot => (matchRoot i j).trans edge) bad.edgeDegreeUpper

def GraphRow.ofCut {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ)
    (color : Fin k → Bool) (profile : (Fin k → Bool) → Option Bool) : GraphRow n h lo hi where
  order := k + 2
  fits := fit
  raw := conditionedExpectedCut n (rootMatches word) color profile 52
  nonnegative _ bad :=
    sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless
      (rootMatches word) color profile 52 bad.cutLower

def GraphRow.ofMoment {n h lo hi k r s : ℕ} (fit : k + s ≤ h) (word : ℕ)
    [Fintype (Overlap (Fin r) (Fin r))]
    [∀ p : Overlap (Fin r) (Fin r), Fintype (Fresh p)]
    (positions : ∀ p : Overlap (Fin r) (Fin r), (Fin r ⊕ Fresh p) ↪ Fin s)
    (flagScore : (Fin r → Fin k → Bool) → AdjMatrix r → ℤ) :
    GraphRow n h lo hi where
  order := k + s
  fits := fit
  raw := conditionedMoment n (rootMatches word) positions flagScore
  nonnegative A _ := sum_conditionedMoment_nonneg A (rootMatches word) positions flagScore

noncomputable def certifiedScore {n h lo hi : ℕ} (rows : List (ℕ × GraphRow n h lo hi)) : AdjMatrix h → ℤ :=
  averageNumerator (fun B => (rows.map (fun (weight, row) => (weight : ℤ) * row.score B)).sum)

def certifiedScoreExec {n h lo hi : ℕ} (rows : List (ℕ × GraphRow n h lo hi))
    (B : AdjMatrix h) : ℤ :=
  (rows.map fun (weight, row) =>
    (weight : ℤ) * ((h - row.order).descFactorial (h - row.order) : ℤ) *
      sumSamples (fun e => row.raw (sample B e))).sum

theorem certifiedScoreExec_eq {n h lo hi : ℕ} (rows : List (ℕ × GraphRow n h lo hi))
    (B : AdjMatrix h) : certifiedScoreExec rows B = certifiedScore rows B := by
  induction rows with
  | nil => simp [certifiedScoreExec, certifiedScore, averageNumerator]
  | cons p ps ih =>
    obtain ⟨weight, row⟩ := p
    simp only [certifiedScoreExec, certifiedScore, averageNumerator, List.map_cons,
      List.sum_cons, sum_add_distrib, ← mul_sum, sumSamples_eq] at ih ⊢
    rw [← ih, GraphRow.score, sum_hostLift, ← mul_assoc]

theorem certificate_eliminates_obstruction {n h lo hi : ℕ} {A : AdjMatrix n} {masks : List ℕ}
    (fit : h ≤ n) (cover : Covers h 0 masks) (rows : List (ℕ × GraphRow n h lo hi))
    (checks : ∀ word ∈ masks, certifiedScore rows (matrix h word) < 0)
    (bad : CutObstruction n lo hi A) : False := by
  apply contradiction_of_sample_scores fit bad.symmetric bad.loopless bad.triangleFree
    cover (certifiedScore rows) (averageNumerator_relabel _) checks
  apply sum_averageNumerator_nonnegative
  let scores := rows.map (fun (w, row) => (w, row.score))
  have h := sum_weighted_scores A scores (by
    intro row hr
    obtain ⟨⟨w, proof⟩, _, rfl⟩ := List.mem_map.1 hr
    exact proof.score_nonnegative A bad)
  dsimp only [scores] at h
  simp_rw [List.map_map] at h
  exact h

end Erdos23Enumeration
