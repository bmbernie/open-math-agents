import CompactCutReplay
import GeneralGramReplay
import IntegerProfileGapReplay

namespace Erdos23Enumeration
open Finset Erdos23Finite

/-- Graph bounds used by finite row certificates at a specified cut threshold. -/
structure ThresholdCutObstruction (n lo hi : ℕ) (threshold : ℤ) (A : AdjMatrix n) : Prop where
  symmetric : Symmetric A
  loopless : Loopless A
  triangleFree : TriangleFree A
  edgeLower : 2 * lo ≤ orderedEdges A
  edgeUpper : orderedEdges A ≤ 2 * hi
  cutLower : ∀ c : Fin n → Bool, threshold ≤
    ∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0

structure ThresholdRootedRow (n h lo hi : ℕ) (threshold : ℤ) where
  row : RootedGraphRow n h lo hi
  nonnegative (A : AdjMatrix n) (bad : ThresholdCutObstruction n lo hi threshold A) :
    0 ≤ ∑ e : Fin (row.rootOrder + row.outerOrder) ↪ Fin n, row.raw (sample A e)

theorem ThresholdRootedRow.score_nonnegative {threshold : ℤ}
    (r : ThresholdRootedRow n h lo hi threshold) (A : AdjMatrix n)
    (bad : ThresholdCutObstruction n lo hi threshold A) :
    0 ≤ ∑ e : Fin h ↪ Fin n, r.row.graphRow.score (sample A e) :=
  sum_hostLift_nonneg A _ _ (r.nonnegative A bad)

def thresholdGraphRows {threshold : ℤ} (rows : List (ℕ × ThresholdRootedRow n h lo hi threshold)) :
    List (ℕ × GraphRow n h lo hi) :=
  rows.map fun (weight, row) => (weight, row.row.graphRow)

theorem threshold_certificate_eliminates {threshold : ℤ} {A : AdjMatrix n} {masks : List ℕ}
    (fit : h ≤ n) (cover : Covers h 0 masks) (rows : List (ℕ × ThresholdRootedRow n h lo hi threshold))
    (checks : ∀ word ∈ masks, certifiedScore (thresholdGraphRows rows) (matrix h word) < 0)
    (bad : ThresholdCutObstruction n lo hi threshold A) : False := by
  apply contradiction_of_sample_scores fit bad.symmetric bad.loopless bad.triangleFree cover
    (certifiedScore (thresholdGraphRows rows)) (averageNumerator_relabel _) checks
  apply sum_averageNumerator_nonnegative
  let scores := rows.map (fun (w, row) => (w, row.row.graphRow.score))
  have nonneg := sum_weighted_scores A scores (by
    intro score mem
    obtain ⟨⟨_, row⟩, _, rfl⟩ := List.mem_map.mp mem
    exact row.score_nonnegative A bad)
  simpa only [thresholdGraphRows, List.map_map, Function.comp_def, scores] using nonneg

private theorem sum_signedEdges (A : AdjMatrix n) (sign : ℤ) :
    (∑ i, ∑ j, adjWeight A sign i j) = sign * (orderedEdges A : ℤ) := by
  unfold orderedEdges degree
  simp_rw [Nat.cast_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  cases hij : A i j <;> simp [adjWeight, hij]

def ThresholdRootedRow.ofLower {threshold : ℤ} (fit : k + 2 ≤ h) (word : ℕ) :
    ThresholdRootedRow n h lo hi threshold where
  row := RootedGraphRow.ofLowerCompact fit word
  nonnegative A bad := by
    change 0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
      conditionedEdges n (rootMatches word) 1 (2 * lo) (sample A e)
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_signedEdges, one_mul]
    exact_mod_cast bad.edgeLower

def ThresholdRootedRow.ofUpper {threshold : ℤ} (fit : k + 2 ≤ h) (word : ℕ) :
    ThresholdRootedRow n h lo hi threshold where
  row := RootedGraphRow.ofUpperCompact fit word
  nonnegative A bad := by
    change 0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
      conditionedEdges n (rootMatches word) (-1) (-(2 * hi)) (sample A e)
    apply sum_conditionedEdges_nonneg bad.symmetric bad.loopless
    rw [sum_signedEdges, neg_one_mul, neg_le_neg_iff]
    exact_mod_cast bad.edgeUpper

def ThresholdRootedRow.ofMoment {threshold : ℤ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (table : List (ℕ × ℤ)) : ThresholdRootedRow n h lo hi threshold where
  row := RootedGraphRow.ofMomentCodes fit word table
  nonnegative A _ := sum_conditionedMomentExec_nonneg A (le_refl _) (rootMatches word) (tableFlagWeight table)

def ThresholdRootedRow.ofCompactMomentOne {threshold : ℤ}
    (fit : k + 2 ≤ h) (word : ℕ) (table : List (ℕ × ℤ)) : ThresholdRootedRow n h lo hi threshold where
  row := RootedGraphRow.ofMomentOneCompact fit word table
  nonnegative A _ := sum_conditionedMomentExec_nonneg A (le_refl _) (rootMatches word) (tableFlagWeight table)

def ThresholdRootedRow.ofIntegerProfileGap {threshold : ℤ} (fit : k + 2 ≤ h) (word : ℕ)
    (offset : ℤ) (contribution : ℕ → ℤ) : ThresholdRootedRow n h lo hi threshold where
  row := RootedGraphRow.ofIntegerProfileGap fit word offset contribution
  nonnegative A _ := RootedGraphRow.integerProfileGap_nonnegative (lo := lo) (hi := hi) fit word offset contribution A

/-- A cut row at the chosen threshold using the compact rooted evaluator. -/
def ThresholdRootedRow.ofCut {threshold : ℤ}
    (bound : threshold ≤ 52) (fit : k + 2 ≤ h)
    (rootGraph rootColors outerColors undecided : ℕ) : ThresholdRootedRow n h lo hi threshold :=
  let color (i : Fin k) := rootColors.testBit i.val
  let profile (p : Fin k → Bool) :=
    if undecided.testBit (profileCode p) then none else some (outerColors.testBit (profileCode p))
  { row :=
      { rootOrder := k
        outerOrder := 2
        word := rootGraph
        fits := fit
        raw := conditionedExpectedCut n (rootMatches rootGraph) color profile threshold
        nonnegative := fun A bad =>
          sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless (rootMatches rootGraph)
            color profile threshold (fun c => bound.trans (bad.cutLower c))
        zero := fun B mismatch => by simp [conditionedExpectedCut, mismatch]
        evaluateAt := fun B root => compactCutTerm B (List.ofFn root) (matrix k rootGraph)
          rootColors outerColors undecided (n - k : ℕ) threshold
        evaluate_eq := fun B => by
          simp only [compactCutTerm_eq]
          exact profiledColorAggregate_eq n B (matrix k rootGraph) color profile threshold }
    nonnegative := fun A bad =>
      sum_conditionedExpectedCut_nonneg bad.symmetric bad.loopless (rootMatches rootGraph)
        color profile threshold bad.cutLower }

#print axioms threshold_certificate_eliminates
end Erdos23Enumeration


