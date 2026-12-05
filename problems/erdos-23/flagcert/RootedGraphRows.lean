import RootedMomentPairs
import RootedCutReplay
import SmallFlagCodes

/-! Use the support of each row to avoid traversing samples on which it is zero. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

structure RootedGraphRow (n h lo hi : ℕ) where
  rootOrder : ℕ
  outerOrder : ℕ
  word : ℕ
  fits : rootOrder + outerOrder ≤ h
  raw : AdjMatrix (rootOrder + outerOrder) → ℤ
  nonnegative (A : AdjMatrix n) (bad : CutObstruction n lo hi A) :
    0 ≤ ∑ e : Fin (rootOrder + outerOrder) ↪ Fin n, raw (sample A e)
  zero (B : AdjMatrix (rootOrder + outerOrder))
    (mismatch : ¬ rootMatches word (sample B (Fin.castAddEmb outerOrder))) : raw B = 0
  evaluateAt : AdjMatrix h → (Fin rootOrder ↪ Fin h) → ℤ
  evaluate_eq (B : AdjMatrix h) :
    (@univ _ (matchingFintype B rootOrder (fun i j => adj word i.val j.val))).sum
      (fun root => evaluateAt B root.1) = rootedSumSamples B (fun i j => adj word i.val j.val) raw

def RootedGraphRow.evaluate {n h lo hi : ℕ} (row : RootedGraphRow n h lo hi)
    (B : AdjMatrix h) : ℤ :=
  (@univ _ (matchingFintype B row.rootOrder (fun i j => adj row.word i.val j.val))).sum
    (fun root => row.evaluateAt B root.1)

def RootedGraphRow.graphRow {n h lo hi : ℕ} (row : RootedGraphRow n h lo hi) :
    GraphRow n h lo hi :=
  ⟨row.rootOrder + row.outerOrder, row.fits, row.raw, row.nonnegative⟩

private def rooted {n h lo hi k r : ℕ} (word : ℕ) (row : GraphRow n h lo hi)
    (order : row.order = k + r)
    (zero : ∀ (B : AdjMatrix (k + r)), ¬ rootMatches word (sample B (Fin.castAddEmb r)) →
      row.raw (order.symm ▸ B) = 0) : RootedGraphRow n h lo hi :=
  { rootOrder := k, outerOrder := r, word := word
    fits := order ▸ row.fits
    raw := fun B => row.raw (order.symm ▸ B)
    nonnegative := by
      obtain ⟨s, fits, raw, good⟩ := row
      dsimp at order
      subst s
      exact good
    zero := zero
    evaluateAt := fun B root => rootedSampleTerm B root (fun C => row.raw (order.symm ▸ C))
    evaluate_eq := fun _ => rfl }

def RootedGraphRow.ofLower {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    RootedGraphRow n h lo hi :=
  let row := rooted (k := k) (r := 2) word (GraphRow.ofLower fit word) rfl fun B hb => by
    simp [GraphRow.ofLower, conditionedEdges, hb]
  { row with
    evaluateAt := fun B root => rootedCutTerm root (n - k : ℕ) (2 * lo) (adjWeight B 1)
    evaluate_eq := fun B => rootedEdgeAggregate_eq n B _ 1 (2 * lo) }

def RootedGraphRow.ofUpper {n h lo hi k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    RootedGraphRow n h lo hi :=
  let row := rooted (k := k) (r := 2) word (GraphRow.ofUpper fit word) rfl fun B hb => by
    simp [GraphRow.ofUpper, conditionedEdges, hb]
  { row with
    evaluateAt := fun B root => rootedCutTerm root (n - k : ℕ) (-(2 * hi)) (adjWeight B (-1))
    evaluate_eq := fun B => rootedEdgeAggregate_eq n B _ (-1) (-(2 * hi)) }

def RootedGraphRow.ofDegree {n h lo hi k : ℕ} (fit : k + 1 ≤ h) (word : ℕ) (i : Fin k) :
    RootedGraphRow n h lo hi :=
  rooted (k := k) (r := 1) word (GraphRow.ofDegree fit word i) rfl fun B hb => by
    simp [GraphRow.ofDegree, conditionedLinear, hb]

def RootedGraphRow.ofAdjacentDegree {n h lo hi k : ℕ} (fit : k + 1 ≤ h)
    (word : ℕ) (i j : Fin k) (edge : adj word i.val j.val = true) : RootedGraphRow n h lo hi :=
  rooted (k := k) (r := 1) word (GraphRow.ofAdjacentDegree fit word i j edge) rfl fun B hb => by
    simp [GraphRow.ofAdjacentDegree, conditionedLinear, hb]

def RootedGraphRow.ofCutCodes {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (rootGraph rootColors outerColors undecided : ℕ) : RootedGraphRow n h lo hi :=
  let row := rooted (k := k) (r := 2) rootGraph
    (GraphRow.ofCutCodes fit rootGraph rootColors outerColors undecided)
    rfl fun B hb => by
      simp [GraphRow.ofCutCodes, GraphRow.ofCut, conditionedExpectedCut, hb]
  let color (i : Fin k) := rootColors.testBit i.val
  let profile (p : Fin k → Bool) :=
    let i := profileCode p
    if undecided.testBit i then none else some (outerColors.testBit i)
  { row with
    evaluateAt := fun B root => rootedColorTerm B root color profile (n - k : ℕ) 52
    evaluate_eq := fun B => rootedColorAggregate_eq n B _ color profile 52 }

def RootedGraphRow.ofCutCodesProfiled {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (rootGraph rootColors outerColors undecided : ℕ) : RootedGraphRow n h lo hi :=
  let row := RootedGraphRow.ofCutCodes fit rootGraph rootColors outerColors undecided
  let P (i j : Fin k) := adj rootGraph i.val j.val
  let color (i : Fin k) := rootColors.testBit i.val
  let profile (p : Fin k → Bool) :=
    let i := profileCode p
    if undecided.testBit i then none else some (outerColors.testBit i)
  { row with
    evaluateAt := fun B root => profiledCutTerm B root P color profile (n - k : ℕ) 52
    evaluate_eq := fun B => profiledColorAggregate_eq n B P color profile 52 }

def RootedGraphRow.ofMomentCodes {n h lo hi k r : ℕ} (fit : k + 2 * r ≤ h) (word : ℕ)
    (table : List (ℕ × ℤ)) : RootedGraphRow n h lo hi :=
  let row := rooted (k := k) (r := 2 * r) word (GraphRow.ofMomentCodes fit word table)
    rfl fun B hb => by simp [GraphRow.ofMomentCodes, conditionedMomentExec, conditionedMoment, hb]
  { row with
    evaluateAt := fun B root => rootedMomentTerm n B root (smallFlagWeight table)
    evaluate_eq := fun B => by
      simp only [smallFlagWeight_eq]
      exact rootedMomentPairs_eq n B _ (tableFlagWeight table) }

theorem RootedGraphRow.ofMomentCodes_raw_zero {n h lo hi k r : ℕ}
    (fit : k + 2 * r ≤ h) (word : ℕ) (table : List (ℕ × ℤ)) :
    let row := RootedGraphRow.ofMomentCodes (n := n) (lo := lo) (hi := hi) fit word table
    row.raw (matrix (row.rootOrder + row.outerOrder) 0) =
      if rootMatches word (matrix k 0) then ((n - k).descFactorial r : ℤ) ^ 2 *
        (smallFlagWeight (k := k) table (fun _ _ => false) (matrix r 0)) ^ 2 else 0 := by
  rw [smallFlagWeight_eq]
  exact conditionedMomentExec_zero n (le_refl (2 * r)) (rootMatches word) (tableFlagWeight table)

def rootedScoreExec {n h lo hi : ℕ} (rows : List (ℕ × RootedGraphRow n h lo hi))
    (B : AdjMatrix h) : ℤ :=
  (rows.map fun (weight, row) =>
    (weight : ℤ) * ((h - (row.rootOrder + row.outerOrder)).descFactorial
      (h - (row.rootOrder + row.outerOrder)) : ℤ) *
      row.evaluate B).sum

theorem rootedScoreExec_eq {n h lo hi : ℕ} (rows : List (ℕ × RootedGraphRow n h lo hi))
    (B : AdjMatrix h) : rootedScoreExec rows B =
      certifiedScore (rows.map fun (weight, row) => (weight, row.graphRow)) B := by
  rw [← certifiedScoreExec_eq]
  induction rows with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨weight, row⟩ := p
    change _ + rootedScoreExec ps B = _ + certifiedScoreExec _ B
    rw [ih]
    congr 1
    exact congrArg (fun x => (weight : ℤ) *
      ((h - (row.rootOrder + row.outerOrder)).descFactorial
        (h - (row.rootOrder + row.outerOrder)) : ℤ) * x)
      ((row.evaluate_eq B).trans (rootedSumSamples_eq B _ row.raw (fun C hc => row.zero C hc)))

end Erdos23Enumeration
