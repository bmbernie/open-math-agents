import PinnedDegreeProfile

/-! Integer certificate rows supported on samples through a distinguished vertex. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

structure PinnedGraphRow (n h lo hi delta : ℕ) where
  order : ℕ
  fits : order ≤ h
  raw : AdjMatrix (order + 1) → ℤ
  nonnegative (A : AdjMatrix n) (pivot : Fin n) (bad : CutObstruction n lo hi A)
    (degreePivot : degree A pivot = delta) (size : h + 1 ≤ n) :
    0 ≤ pinnedSampleSum pivot (fun e => raw (sample A e))

def PinnedGraphRow.ofCutCodes {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h)
    (word rootColors outerColors undecided : ℕ) : PinnedGraphRow n h lo hi delta where
  order := k + 2
  fits := fit
  raw := conditionedExpectedCut n (rootMatches word) (fun i => rootColors.testBit i.val)
    (fun p => if undecided.testBit (profileCode p) then none else some (outerColors.testBit (profileCode p))) 52
  nonnegative _A pivot bad _ _ :=
    sum_conditionedExpectedCut_selected_nonneg bad.symmetric bad.loopless
      (fun root : Fin (k + 1) ↪ Fin n => root 0 = pivot) (rootMatches word)
      (fun i => rootColors.testBit i.val)
      (fun p => if undecided.testBit (profileCode p) then none else some (outerColors.testBit (profileCode p)))
      52 bad.cutLower

def PinnedGraphRow.ofMomentOne {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h) (word : ℕ)
    (table : List (ℕ × ℤ)) : PinnedGraphRow n h lo hi delta where
  order := k + 2
  fits := fit
  raw := conditionedMomentExec (k := k + 1) (r := 1) (h := 2) n (by decide)
    (rootMatches word) (smallFlagWeight table)
  nonnegative A pivot _ _ _ := by
    let _ := overlapFintype 1
    let _ : ∀ p : Overlap (Fin 1) (Fin 1), Fintype (Fresh p) := freshFintype
    exact sum_conditionedMoment_selected_nonneg A (fun root : Fin (k + 1) ↪ Fin n => root 0 = pivot)
      (rootMatches word) (overlapPositions (h := 2) (r := 1) (by decide)) (smallFlagWeight table)

def PinnedGraphRow.ofPivotProfile {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h)
    (word profile : ℕ) (sign : ℤ) : PinnedGraphRow n h lo hi delta where
  order := k + 2
  fits := fit
  raw := PinnedDegreeProfile.pivotProfileRaw n delta word profile sign
  nonnegative A pivot _ hd size := by
    rw [PinnedDegreeProfile.sum_pivotProfileRaw_zero (by omega) A pivot delta word profile hd sign]

def PinnedGraphRow.score {n h lo hi delta : ℕ} (row : PinnedGraphRow n h lo hi delta) :
    AdjMatrix (h + 1) → ℤ :=
  hostLift (Fin.castLEEmb (Nat.succ_le_succ row.fits)) row.raw

theorem PinnedGraphRow.score_nonnegative {n h lo hi delta : ℕ}
    (row : PinnedGraphRow n h lo hi delta) (A : AdjMatrix n) (pivot : Fin n)
    (bad : CutObstruction n lo hi A) (hd : degree A pivot = delta) (size : h + 1 ≤ n) :
    0 ≤ pinnedSampleSum pivot (fun e => row.score (sample A e)) := by
  rw [PinnedGraphRow.score, sum_pinnedHostLift A pivot row.fits row.raw]
  exact mul_nonneg (Int.natCast_nonneg _) (row.nonnegative A pivot bad hd size)

theorem pinnedSampleSum_add {n h : ℕ} (pivot : Fin n)
    (f g : (Fin (h + 1) ↪ Fin n) → ℤ) :
    pinnedSampleSum pivot (fun e => f e + g e) =
      pinnedSampleSum pivot f + pinnedSampleSum pivot g := by
  unfold pinnedSampleSum
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e _
  by_cases he : e 0 = pivot <;> simp [he]

theorem pinnedSampleSum_mul {n h : ℕ} (pivot : Fin n)
    (c : ℤ) (f : (Fin (h + 1) ↪ Fin n) → ℤ) :
    pinnedSampleSum pivot (fun e => c * f e) = c * pinnedSampleSum pivot f := by
  unfold pinnedSampleSum
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  by_cases he : e 0 = pivot <;> simp [he]

noncomputable def pinnedCertifiedScore {n h lo hi delta : ℕ}
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) : AdjMatrix (h + 1) → ℤ :=
  pinnedAverage (fun B => (rows.map fun (w, row) => (w : ℤ) * row.score B).sum)

theorem pinnedCertifiedScore_nonneg {n h lo hi delta : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (fit : h + 1 ≤ n) (bad : CutObstruction n lo hi A) (hd : degree A pivot = delta)
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) :
    0 ≤ pinnedSampleSum pivot (fun e => pinnedCertifiedScore rows (sample A e)) := by
  apply pinnedAverage_nonnegative
  induction rows with
  | nil => simp [pinnedSampleSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [List.map_cons, List.sum_cons, pinnedSampleSum_add, pinnedSampleSum_mul]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (row.score_nonnegative A pivot bad hd fit)) ih

theorem pinnedCertificate_eliminates {n h lo hi delta : ℕ} {A : AdjMatrix n} (pivot : Fin n)
    (fit : h + 1 ≤ n) (bad : CutObstruction n lo hi A) (hd : degree A pivot = delta)
    {masks : List ℕ} (cover : Covers (h + 1) 0 masks)
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta))
    (checked : ∀ word ∈ masks, ∀ j : Fin (h + 1),
      pinnedCertifiedScore rows (relabel (matrix (h + 1) word) (Equiv.swap 0 j)) < 0) : False := by
  exact pinnedScore_contradiction pivot fit bad.symmetric bad.loopless bad.triangleFree
    cover (pinnedCertifiedScore rows) (pinnedAverage_relabel _) checked
    (pinnedCertifiedScore_nonneg pivot fit bad hd rows)

theorem pinnedCertificate_eliminates_pointFirst {n h lo hi delta : ℕ} {A : AdjMatrix n}
    (pivot : Fin n) (fit : h + 1 ≤ n) (bad : CutObstruction n lo hi A) (hd : degree A pivot = delta)
    {masks : List ℕ} (cover : Covers (h + 1) 0 masks)
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta))
    (checked : ∀ word ∈ masks, ∀ j : Fin (h + 1),
      pinnedCertifiedScore rows (relabel (matrix (h + 1) word) (pointFirst j)) < 0) : False := by
  apply pinnedCertificate_eliminates pivot fit bad hd cover rows
  intro word hword j
  have h := pinnedAverage_pointFirst
    (fun B => (rows.map fun (w, row) => (w : ℤ) * row.score B).sum)
    (matrix (h + 1) word) j
  exact Eq.mp (congrArg (fun value : ℤ => value < 0) h) (checked word hword j)

def pinnedSumSamples {n h : ℕ} (pivot : Fin n) (f : (Fin (h + 1) ↪ Fin n) → ℤ) : ℤ :=
  sumSamples fun e => if e 0 = pivot then f e else 0

theorem pinnedSumSamples_eq {n h : ℕ} (pivot : Fin n) (f : (Fin (h + 1) ↪ Fin n) → ℤ) :
    pinnedSumSamples pivot f = pinnedSampleSum pivot f := by
  rw [pinnedSumSamples, sumSamples_eq, pinnedSampleSum]

def pinnedCertifiedScoreExec {n h lo hi delta : ℕ}
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) (B : AdjMatrix (h + 1)) : ℤ :=
  (rows.map fun (w, row) => (w : ℤ) * ((h - row.order).descFactorial (h - row.order) : ℤ) *
    pinnedSumSamples 0 (fun e => row.raw (sample B e))).sum

theorem pinnedCertifiedScoreExec_eq {n h lo hi delta : ℕ}
    (rows : List (ℕ × PinnedGraphRow n h lo hi delta)) (B : AdjMatrix (h + 1)) :
    pinnedCertifiedScoreExec rows B = pinnedCertifiedScore rows B := by
  induction rows with
  | nil => simp [pinnedCertifiedScoreExec, pinnedCertifiedScore, pinnedAverage, pinnedSampleSum]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [pinnedCertifiedScoreExec, pinnedCertifiedScore, pinnedAverage, List.map_cons,
      List.sum_cons, pinnedSampleSum_add, pinnedSampleSum_mul] at ih ⊢
    rw [ih, PinnedGraphRow.score, sum_pinnedHostLift B 0 row.fits row.raw, pinnedSumSamples_eq]
    rw [show (h + 1) - (row.order + 1) = h - row.order by omega, mul_assoc]

end Erdos23Enumeration
