import PinnedPairReplay
import PinnedProfileStatistics

/-! Evaluate pointed rows on compact lists of matching roots. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

def PinnedProfileRow.compactTerm {h k : ℕ} (n delta word : ℕ) (row : PinnedProfileRow)
    (B : AdjMatrix h) (root : List (Fin h)) : ℤ :=
  let P := matrix (k + 1) word
  match row with
  | .cut rootColors outerColors undecided =>
    compactCutTerm B root P rootColors outerColors undecided (n - (k + 1) : ℕ) 52
  | .moment weights =>
    compactMomentOneTerm n B root (fun a b => (weights.lookup a).getD 0 * (weights.lookup b).getD 0)
  | .degreeProfile profile sign =>
    PinnedDegreeProfile.compactPivotProfileTerm n delta profile P B root sign

theorem PinnedProfileRow.compactTerm_eq {h k : ℕ} (fit : k + 3 ≤ h) (n delta word : ℕ)
    (row : PinnedProfileRow) (B : AdjMatrix h) (root : Fin (k + 1) ↪ Fin h)
    (matched : Matches B (matrix (k + 1) word) root) :
    row.compactTerm (k := k) n delta word B (List.ofFn root) =
      rootedSampleTerm B root (row.rawAt n delta k word) := by
  cases row with
  | cut rootColors outerColors undecided =>
    simp only [PinnedProfileRow.compactTerm]
    rw [compactCutTerm_eq, profiledCutTerm_eq _ _ _ matched,
      rootedColorTerm_eq_sample _ _ _ _ _ _ _ matched]
    rfl
  | moment weights =>
    simp only [PinnedProfileRow.compactTerm]
    rw [compactMomentOneTerm_eq, blockRootExec_eq_pairs]
    change _ = rootedSampleTerm B root (conditionedMomentExec (r := 1) (h := 2) n
      (by decide) (fun H => ∀ i j, H i j = matrix (k + 1) word i j) (smallFlagWeight weights))
    rw [← rootedMomentTerm_eq_sample n B (matrix (k + 1) word) (smallFlagWeight weights) root matched,
      rootedMomentTerm_eq_pairs]
    rfl
  | degreeProfile profile sign =>
    exact PinnedDegreeProfile.compactPivotProfileTerm_eq fit n delta word profile B root matched sign

theorem PinnedProfileRow.rawAt_zero {k n delta word : ℕ} (row : PinnedProfileRow)
    (B : AdjMatrix ((k + 1) + 2)) (hm : ¬ Matches B (matrix (k + 1) word) (Fin.castAddEmb 2)) :
    row.rawAt n delta k word B = 0 := by
  have hw : ¬ rootMatches word (sample B (Fin.castAddEmb 2)) := hm
  cases row <;> simp only [PinnedProfileRow.rawAt, conditionedExpectedCut, conditionedMomentExec,
    conditionedMoment, PinnedDegreeProfile.pivotProfileRaw, if_neg hw]

theorem PinnedProfileRow.sum_compactTerm {h k : ℕ} (fit : k + 2 ≤ h) (n delta word : ℕ)
    (row : PinnedProfileRow) (B : AdjMatrix (h + 1)) :
    ((pinnedCompactRootLists B (matrix (k + 1) word) 0).map
      (row.compactTerm (k := k) n delta word B)).sum =
        pinnedSampleSum 0 (fun e => row.rawAt n delta k word (sample B e)) := by
  rw [sum_pinnedCompactRootLists, ← pinnedRootedSumSamples_eq B (matrix (k + 1) word) 0
    (row.rawAt n delta k word) row.rawAt_zero]
  unfold pinnedRootedSumSamples
  apply sum_congr rfl
  intro root _
  by_cases hp : root.1 0 = 0
  · simp only [hp, if_true]
    exact row.compactTerm_eq (Nat.succ_le_succ fit) n delta word B root.1 root.2
  · simp [hp]

private theorem List.sum_map_mul_add_int {α : Type*} (xs : List α) (f g : α → ℤ) (a : ℤ) :
    (xs.map fun x => a * f x + g x).sum = a * (xs.map f).sum + (xs.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

theorem pinnedCertifiedScore_append {n h lo hi delta : ℕ}
    (xs ys : List (ℕ × PinnedGraphRow n h lo hi delta)) (B : AdjMatrix (h + 1)) :
    pinnedCertifiedScore (xs ++ ys) B = pinnedCertifiedScore xs B + pinnedCertifiedScore ys B := by
  simp only [pinnedCertifiedScore, pinnedAverage, List.map_append, List.sum_append, pinnedSampleSum_add]

def PinnedProfileGroup.compactScore {h : ℕ} (group : PinnedProfileGroup h) (n delta : ℕ)
    (B : AdjMatrix (h + 1)) : ℤ :=
  let k := group.suffixRootOrder
  if hk : k + 2 = h then
    pinnedPairScore (k := k) n delta group.word group.rows
      (cast (congrArg (fun h => AdjMatrix (h + 1)) hk.symm) B)
  else
    let roots := pinnedCompactRootLists B (matrix (k + 1) group.word) 0
    let factor : ℤ := ((h - (k + 2)).descFactorial (h - (k + 2)) : ℕ)
    factor * (roots.map fun root => (group.rows.map fun (w, row) =>
      (w : ℤ) * row.compactTerm (k := k) n delta group.word B root).sum).sum

theorem PinnedProfileGroup.compactScore_eq {h : ℕ} (group : PinnedProfileGroup h) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : group.compactScore n delta B =
      pinnedCertifiedScore (group.graphRows n lo hi delta) B := by
  obtain ⟨k, fit, word, rows⟩ := group
  by_cases hk : k + 2 = h
  · subst h
    simpa [PinnedProfileGroup.compactScore, PinnedProfileGroup.graphRows, pinnedPairGraphRows] using
      pinnedPairGraphScore_eq n lo hi delta word rows B
  · simp only [PinnedProfileGroup.compactScore, PinnedProfileGroup.graphRows, dif_neg hk,
      ← pinnedCertifiedScoreExec_eq]
    induction rows with
    | nil => simp [pinnedCertifiedScoreExec]
    | cons p rows ih =>
      obtain ⟨w, row⟩ := p
      simp only [pinnedCertifiedScoreExec, List.map_cons, List.map_map, List.sum_cons,
        Function.comp_def] at ih ⊢
      rw [List.sum_map_mul_add_int, mul_add, ih, row.sum_compactTerm fit, pinnedSumSamples_eq]
      cases row <;>
        simp only [PinnedProfileRow.toGraphRow, PinnedProfileRow.rawAt, PinnedGraphRow.ofCutCodes,
          PinnedGraphRow.ofMomentOne, PinnedGraphRow.ofPivotProfile, cutColor, add_left_inj] <;> ring

def pinnedGroupedScore {h : ℕ} (groups : List (PinnedProfileGroup h)) (n delta : ℕ)
    (B : AdjMatrix (h + 1)) : ℤ :=
  (groups.map fun group => group.compactScore n delta B).sum

theorem pinnedGroupedScore_eq {h : ℕ} (groups : List (PinnedProfileGroup h)) (n lo hi delta : ℕ)
    (B : AdjMatrix (h + 1)) : pinnedGroupedScore groups n delta B =
      pinnedCertifiedScore (groups.flatMap fun group => group.graphRows n lo hi delta) B := by
  induction groups with
  | nil => simp [pinnedGroupedScore, pinnedCertifiedScore, pinnedAverage, pinnedSampleSum]
  | cons group groups ih =>
    simp only [pinnedGroupedScore, List.map_cons, List.sum_cons, List.flatMap_cons,
      pinnedCertifiedScore_append, group.compactScore_eq n lo hi delta] at ih ⊢
    rw [ih]

end Erdos23Enumeration
