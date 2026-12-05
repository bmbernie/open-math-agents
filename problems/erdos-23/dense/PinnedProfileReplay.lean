import PinnedGraphRows
import PinnedHostReplay

/-! Share the root comparison across rows using the same pointed graph. -/

namespace Erdos23Enumeration

open Erdos23Finite

inductive PinnedProfileRow where
  | cut (rootColors outerColors undecided : ℕ)
  | moment (weights : List (ℕ × ℤ))
  | degreeProfile (profile : ℕ) (sign : ℤ)

def PinnedProfileRow.toGraphRow {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h) (word : ℕ) :
    PinnedProfileRow → PinnedGraphRow n h lo hi delta
  | .cut rootColors outerColors undecided =>
    PinnedGraphRow.ofCutCodes fit word rootColors outerColors undecided
  | .moment weights => PinnedGraphRow.ofMomentOne fit word weights
  | .degreeProfile profile sign => PinnedGraphRow.ofPivotProfile fit word profile sign

private theorem PinnedProfileRow.score_zero {n h lo hi delta k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (type : PinnedProfileRow) (B : AdjMatrix (h + 1))
    (bad : ¬ rootMatches word (sample B (Fin.castLEEmb (show k + 1 ≤ h + 1 by omega)))) :
    (type.toGraphRow (n := n) (lo := lo) (hi := hi) (delta := delta) fit word).score B = 0 := by
  have before : (Fin.castAddEmb 2).trans (Fin.castLEEmb (Nat.succ_le_succ fit)) =
      (Fin.castLEEmb (show k + 1 ≤ h + 1 by omega)) := by
    apply Function.Embedding.ext
    intro i
    rfl
  cases type <;> simp only [PinnedProfileRow.toGraphRow, PinnedGraphRow.ofCutCodes,
    PinnedGraphRow.ofMomentOne, PinnedGraphRow.ofPivotProfile, PinnedGraphRow.score, hostLift,
    conditionedExpectedCut, conditionedMomentExec, conditionedMoment,
    PinnedDegreeProfile.pivotProfileRaw, sample_sample, before, if_neg bad]

structure PinnedProfileGroup (h : ℕ) where
  suffixRootOrder : ℕ
  fit : suffixRootOrder + 2 ≤ h
  word : ℕ
  rows : List (ℕ × PinnedProfileRow)

def PinnedProfileGroup.graphRows {h : ℕ} (group : PinnedProfileGroup h) (n lo hi delta : ℕ) :
    List (ℕ × PinnedGraphRow n h lo hi delta) :=
  group.rows.map fun (w, r) => (w, r.toGraphRow group.fit group.word)

def PinnedProfileGroup.score {h : ℕ} (group : PinnedProfileGroup h) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : ℤ :=
  let root := Fin.castLEEmb (show group.suffixRootOrder + 1 ≤ h + 1 from by have := group.fit; omega)
  if rootMatches group.word (sample B root) then
    ((group.graphRows n lo hi delta).map fun (w, row) => (w : ℤ) * row.score B).sum
  else 0

theorem PinnedProfileGroup.score_eq {h : ℕ} (group : PinnedProfileGroup h) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : group.score n lo hi delta B =
      ((group.graphRows n lo hi delta).map fun (w, row) => (w : ℤ) * row.score B).sum := by
  unfold PinnedProfileGroup.score
  dsimp only
  split
  · rfl
  · rename_i hzero
    simp only [PinnedProfileGroup.graphRows, List.map_map]
    induction group.rows with
    | nil => rfl
    | cons r rs ih =>
      obtain ⟨w, type⟩ := r
      simp only [List.map_cons, List.sum_cons, Function.comp_apply]
      rw [← ih, PinnedProfileRow.score_zero group.fit group.word type B hzero, mul_zero]
      rfl

def pinnedProfileScore {h : ℕ} (groups : List (PinnedProfileGroup h)) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : ℤ :=
  pinnedAverageExec (fun sample => (groups.map fun g => g.score n lo hi delta sample).sum) B

theorem pinnedProfileScore_eq {h : ℕ} (groups : List (PinnedProfileGroup h)) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : pinnedProfileScore groups n lo hi delta B =
      pinnedCertifiedScore (groups.flatMap fun g => g.graphRows n lo hi delta) B := by
  have point (H : AdjMatrix (h + 1)) :
      (groups.map fun g => g.score n lo hi delta H).sum =
        ((groups.flatMap fun g => g.graphRows n lo hi delta).map
          fun (w, row) => (w : ℤ) * row.score H).sum := by
    induction groups with
    | nil => rfl
    | cons group groups ih =>
      simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.map_append, List.sum_append,
        group.score_eq, ih]
  simp only [pinnedProfileScore, pinnedAverageExec_eq, point, pinnedCertifiedScore]

end Erdos23Enumeration
