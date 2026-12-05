import FlagRowData
import RootedGraphRows

/-! Order-six certificate rows for the sparse twenty-three-vertex problem. -/

namespace Erdos23Catalogue.SparseFlag

open Finset Erdos23Enumeration Erdos23Finite
open scoped BigOperators

structure Obstruction (lo hi : ℕ) (A : AdjMatrix 23) : Prop where
  symmetric : Symmetric A
  loopless : Loopless A
  triangleFree : TriangleFree A
  edgeLower : 2 * lo ≤ orderedEdges A
  edgeUpper : orderedEdges A ≤ 2 * hi
  degreeUpper : ∀ i, degree A i ≤ 9
  saturated : ∀ i j, i ≠ j → A i j = false →
    ∃ z, A i z = true ∧ A j z = true
  cutLower : ∀ c : Fin 23 → Bool, (40 : ℤ) ≤
    ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0

structure Row (lo hi : ℕ) where
  order : ℕ
  fits : order ≤ 6
  raw : AdjMatrix order → ℤ
  nonnegative (A : AdjMatrix 23) (bad : Obstruction lo hi A) :
    0 ≤ ∑ e : Fin order ↪ Fin 23, raw (sample A e)

private theorem sum_adjWeight (A : AdjMatrix 23) (sign : ℤ) :
    (∑ i, ∑ j, adjWeight A sign i j) = sign * (orderedEdges A : ℤ) := by
  unfold orderedEdges degree
  simp_rw [Nat.cast_sum, mul_sum]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
    cases hij : A i j <;> simp [adjWeight, hij]

def Row.upper {lo hi k : ℕ} (fit : k + 2 ≤ 6) (word : ℕ) : Row lo hi where
  order := k + 2
  fits := fit
  raw := conditionedEdges 23 (rootMatches word) (-1) (-(2 * hi))
  nonnegative A bad := by
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_adjWeight, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast bad.edgeUpper

def Row.lower {lo hi k : ℕ} (fit : k + 2 ≤ 6) (word : ℕ) : Row lo hi where
  order := k + 2
  fits := fit
  raw := conditionedEdges 23 (rootMatches word) 1 (2 * lo)
  nonnegative A bad := by
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_adjWeight, one_mul]
    exact_mod_cast bad.edgeLower

def Row.degreeUpper {lo hi k : ℕ} (fit : k + 1 ≤ 6) (word : ℕ) (i : Fin k) : Row lo hi where
  order := k + 1
  fits := fit
  raw := conditionedLinear 23 (rootMatches word) 9 (fun p => -(if p i then (1 : ℤ) else 0))
  nonnegative A bad := sum_conditionedDegreeUpper_nonneg A (rootMatches word) i 9 bad.degreeUpper

def Row.commonNeighbor {lo hi k : ℕ} (fit : k + 1 ≤ 6)
    (word : ℕ) (i j : Fin k) (hne : i ≠ j) (hnadj : adj word i.val j.val = false) : Row lo hi where
  order := k + 1
  fits := fit
  raw := conditionedLinear 23 (rootMatches word) (-1)
    (fun p => if p i && p j then (1 : ℤ) else 0)
  nonnegative A bad := by
    apply sum_conditionedLinear_nonneg
    intro root hroot
    obtain ⟨z, hz₁, hz₂⟩ := bad.saturated (root i) (root j)
      (fun h => hne (root.injective h)) ((hroot i j).trans hnadj)
    have hz : (if rootProfile A root z i && rootProfile A root z j then (1 : ℤ) else 0) = 1 := by
      simp [rootProfile, hz₁, hz₂]
    have hsum := Finset.single_le_sum (f := fun x : Fin 23 =>
      if rootProfile A root x i && rootProfile A root x j then (1 : ℤ) else 0)
      (fun x _ => by split <;> norm_num) (mem_univ z)
    rw [hz] at hsum
    omega

private def profileColor {k : ℕ} (outerColors undecided : ℕ) (profile : Fin k → Bool) :
    Option Bool :=
  let i := profileCode profile
  if undecided.testBit i then none else some (outerColors.testBit i)

def Row.cut {lo hi k : ℕ} (fit : k + 2 ≤ 6) (word rootColors outerColors undecided : ℕ) :
    Row lo hi where
  order := k + 2
  fits := fit
  raw := conditionedExpectedCut 23 (rootMatches word) (fun i : Fin k => rootColors.testBit i.val)
    (profileColor outerColors undecided) 40
  nonnegative _ bad :=
    sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless (rootMatches word)
      (fun i : Fin k => rootColors.testBit i.val) (profileColor outerColors undecided) 40 bad.cutLower

def Row.moment {lo hi k r : ℕ} (fit : k + 2 * r ≤ 6) (word : ℕ) (table : List (ℕ × ℤ)) :
    Row lo hi where
  order := k + 2 * r
  fits := fit
  raw := conditionedMomentExec 23 (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)
  nonnegative A _ :=
    sum_conditionedMomentExec_nonneg A (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)

def Row.score {lo hi : ℕ} (row : Row lo hi) : AdjMatrix 6 → ℤ :=
  hostLift (Fin.castLEEmb row.fits) row.raw

private noncomputable def certifiedScore {lo hi : ℕ} (rows : List (ℕ × Row lo hi)) :
    AdjMatrix 6 → ℤ :=
  averageNumerator (fun B => (rows.map (fun (weight, row) => (weight : ℤ) * row.score B)).sum)

def computedScore {lo hi : ℕ} (rows : List (ℕ × Row lo hi)) (B : AdjMatrix 6) : ℤ :=
  (rows.map fun (weight, row) =>
    (weight : ℤ) * ((6 - row.order).descFactorial (6 - row.order) : ℤ) *
      sumSamples (fun e => row.raw (sample B e))).sum

private theorem computedScore_eq {lo hi : ℕ} (rows : List (ℕ × Row lo hi))
    (B : AdjMatrix 6) : computedScore rows B = certifiedScore rows B := by
  induction rows with
  | nil => simp [computedScore, certifiedScore, averageNumerator]
  | cons p ps ih =>
    obtain ⟨weight, row⟩ := p
    simp only [computedScore, certifiedScore, averageNumerator, List.map_cons,
      List.sum_cons, sum_add_distrib, ← mul_sum, sumSamples_eq] at ih ⊢
    rw [← ih, Row.score, sum_hostLift, ← mul_assoc]

theorem eliminate {lo hi : ℕ} {A : AdjMatrix 23} {words : List ℕ}
    (covered : Covers 6 0 words) (rows : List (ℕ × Row lo hi))
    (negative : ∀ word ∈ words, computedScore rows (matrix 6 word) < 0)
    (bad : Obstruction lo hi A) : False := by
  apply contradiction_of_sample_scores (by decide : 6 ≤ 23) bad.symmetric bad.loopless
    bad.triangleFree covered (certifiedScore rows) (averageNumerator_relabel _)
    (fun word hw => by rw [← computedScore_eq]; exact negative word hw)
  apply sum_averageNumerator_nonnegative
  let scores := rows.map (fun (w, row) => (w, row.score))
  have h := sum_weighted_scores A scores (by
    intro row hr
    obtain ⟨⟨w, proof⟩, _, rfl⟩ := List.mem_map.1 hr
    exact sum_hostLift_nonneg A _ _ (proof.nonnegative A bad))
  dsimp only [scores] at h
  simp_rw [List.map_map] at h
  exact h

/-- A row with an evaluator restricted to its matching roots. -/
structure FastRow (lo hi : ℕ) where
  row : Row lo hi
  evaluate : AdjMatrix 6 → ℤ
  evaluate_eq (B : AdjMatrix 6) : evaluate B = sumSamples (fun e => row.raw (sample B e))

private theorem evaluation_eq {lo hi : ℕ} (row : RootedGraphRow 23 6 lo hi) (B : AdjMatrix 6) :
    row.evaluate B = sumSamples (fun e => row.raw (sample B e)) :=
  (row.evaluate_eq B).trans (rootedSumSamples_eq B _ row.raw (fun C hc => row.zero C hc))

def FastRow.upper {lo hi k : ℕ} (fit : k + 2 ≤ 6) (word : ℕ) : FastRow lo hi :=
  let root := RootedGraphRow.ofUpper (n := 23) (lo := lo) (hi := hi) fit word
  ⟨Row.upper fit word, root.evaluate, evaluation_eq root⟩

def FastRow.lower {lo hi k : ℕ} (fit : k + 2 ≤ 6) (word : ℕ) : FastRow lo hi :=
  let root := RootedGraphRow.ofLower (n := 23) (lo := lo) (hi := hi) fit word
  ⟨Row.lower fit word, root.evaluate, evaluation_eq root⟩

def FastRow.moment {lo hi k r : ℕ} (fit : k + 2 * r ≤ 6) (word : ℕ)
    (table : List (ℕ × ℤ)) : FastRow lo hi :=
  let root := RootedGraphRow.ofMomentCodes (n := 23) (lo := lo) (hi := hi) fit word table
  ⟨Row.moment fit word table, root.evaluate, evaluation_eq root⟩

def FastRow.degreeUpper {lo hi k : ℕ} (fit : k + 1 ≤ 6) (word : ℕ) (i : Fin k) :
    FastRow lo hi where
  row := Row.degreeUpper fit word i
  evaluate B := rootedSumSamples B (matrix k word) (Row.degreeUpper (lo := lo) (hi := hi) fit word i).raw
  evaluate_eq B := by
    apply rootedSumSamples_eq
    intro C hc
    change ¬rootMatches word (sample C (Fin.castAddEmb 1)) at hc
    simp [Row.degreeUpper, conditionedLinear, hc]

def FastRow.commonNeighbor {lo hi k : ℕ} (fit : k + 1 ≤ 6)
    (word : ℕ) (i j : Fin k) (hne : i ≠ j) (hnadj : adj word i.val j.val = false) :
    FastRow lo hi where
  row := Row.commonNeighbor fit word i j hne hnadj
  evaluate B := rootedSumSamples B (matrix k word)
    (Row.commonNeighbor (lo := lo) (hi := hi) fit word i j hne hnadj).raw
  evaluate_eq B := by
    apply rootedSumSamples_eq
    intro C hc
    change ¬rootMatches word (sample C (Fin.castAddEmb 1)) at hc
    simp [Row.commonNeighbor, conditionedLinear, hc]

def FastRow.cut {lo hi k : ℕ} (fit : k + 2 ≤ 6)
    (word rootColors outerColors undecided : ℕ) : FastRow lo hi :=
  let colors (i : Fin k) := rootColors.testBit i.val
  let profile := profileColor (k := k) outerColors undecided
  let P := matrix k word
  { row := Row.cut fit word rootColors outerColors undecided
    evaluate := fun B => (@univ _ (matchingFintype B k P)).sum
      (fun root => profiledCutTerm B root.1 P colors profile (23 - k : ℕ) 40)
    evaluate_eq := fun B => by
      rw [profiledColorAggregate_eq]
      apply rootedSumSamples_eq
      intro C hc
      change ¬(∀ i j, sample C (Fin.castAddEmb 2) i j = P i j) at hc
      simp [conditionedExpectedCut, hc] }

def fastScore {lo hi : ℕ} (rows : List (ℕ × FastRow lo hi)) (B : AdjMatrix 6) : ℤ :=
  (rows.map fun (weight, row) =>
    (weight : ℤ) * ((6 - row.row.order).descFactorial (6 - row.row.order) : ℤ) *
      row.evaluate B).sum

theorem fastScore_append {lo hi : ℕ} (a b : List (ℕ × FastRow lo hi)) (B : AdjMatrix 6) :
    fastScore (a ++ b) B = fastScore a B + fastScore b B := by
  simp [fastScore]

private theorem fastScore_eq {lo hi : ℕ} (rows : List (ℕ × FastRow lo hi))
    (B : AdjMatrix 6) :
    fastScore rows B = computedScore (rows.map fun (w, row) => (w, row.row)) B := by
  simp [fastScore, computedScore, List.map_map, Function.comp_def, FastRow.evaluate_eq]

/-- On an edgeless host all embeddings give the same sample. -/
def emptyScore {lo hi : ℕ} (rows : List (ℕ × FastRow lo hi)) : ℤ :=
  ((6 : ℕ).descFactorial 6 : ℤ) *
    (rows.map fun (weight, row) => (weight : ℤ) * row.row.raw (matrix row.row.order 0)).sum

theorem emptyScore_eq {lo hi : ℕ} (rows : List (ℕ × FastRow lo hi)) :
    emptyScore rows = fastScore rows (matrix 6 0) := by
  rw [fastScore_eq, computedScore_eq]
  have emptySample {a b : ℕ} (p : Fin a ↪ Fin b) :
      sample (matrix b 0) p = matrix a 0 := by
    funext i j
    simp [sample, matrix, adj]
  unfold emptyScore certifiedScore averageNumerator
  simp only [Row.score, hostLift, emptySample, sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_embedding_eq, Fintype.card_fin, List.map_map, Function.comp_def]

theorem eliminate_fast {lo hi : ℕ} {A : AdjMatrix 23} {words : List ℕ}
    (covered : Covers 6 0 words) (rows : List (ℕ × FastRow lo hi))
    (negative : ∀ word ∈ words, fastScore rows (matrix 6 word) < 0)
    (bad : Obstruction lo hi A) : False :=
  eliminate covered (rows.map fun (w, row) => (w, row.row))
    (fun word hw => by rw [← fastScore_eq]; exact negative word hw) bad

end Erdos23Catalogue.SparseFlag
