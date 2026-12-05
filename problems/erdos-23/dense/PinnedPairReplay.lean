import TwoOutsideReplay
import PinnedProfileReplay
import PinnedRootedSum

/-! Evaluate pointed certificate rows from the two remaining adjacency profiles. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

def PinnedProfileRow.rawAt (n delta k word : ℕ) :
    PinnedProfileRow → AdjMatrix ((k + 1) + 2) → ℤ
  | .cut rootColors outerColors undecided =>
    conditionedExpectedCut n (rootMatches word) (fun i => rootColors.testBit i.val)
      (fun p => cutColor outerColors undecided (profileCode p)) 52
  | .moment weights =>
    conditionedMomentExec (r := 1) (h := 2) n (by decide) (rootMatches word) (smallFlagWeight weights)
  | .degreeProfile profile sign => PinnedDegreeProfile.pivotProfileRaw n delta word profile sign

def PinnedProfileRow.pairValue (n delta k word : ℕ) (kind : PinnedProfileRow)
    (key : TwoOutsideKey) : ℤ :=
  match kind with
  | .cut rootColors outerColors undecided =>
    (PairScoredRow.ofCut (n := n) (k := k + 1) (lo := 0) (hi := 0) word
      rootColors outerColors undecided).evaluate key
  | .moment weights =>
    (PairScoredRow.ofMoment (n := n) (k := k + 1) (lo := 0) (hi := 0) word weights).evaluate key
  | .degreeProfile profile sign =>
    let t : ℤ := (n - (k + 1) : ℕ)
    let inside : ℤ := (degree (matrix (k + 1) word) 0 : ℤ) - delta
    let a := PinnedDegreeProfile.indicator (key.left.testBit 0)
    let b := PinnedDegreeProfile.indicator (key.right.testBit 0)
    let p := PinnedDegreeProfile.indicator (key.left == profile)
    let q := PinnedDegreeProfile.indicator (key.right == profile)
    sign * (PinnedDegreeProfile.pivotProfileTerm t inside a p q +
      PinnedDegreeProfile.pivotProfileTerm t inside b q p)

private theorem pairValue_degree {k n delta word profile : ℕ} (sign : ℤ)
    (B : AdjMatrix ((k + 1) + 2)) (root : Fin (k + 1) ↪ Fin ((k + 1) + 2))
    (hm : Matches B (matrix (k + 1) word) root) :
    PinnedProfileRow.pairValue n delta k word (.degreeProfile profile sign)
      (twoOutsideKey B (List.ofFn root)) =
        rootedSampleTerm B root (PinnedDegreeProfile.pivotProfileRaw n delta word profile sign) := by
  obtain ⟨x, y, hxy, hne⟩ := compactOutside_pair root
  let N := (k + 1) + 2
  let U := unusedVertices root
  let t : ℤ := (n - (k + 1) : ℕ)
  let inner : ℤ := (degree (matrix (k + 1) word) 0 : ℤ) - delta
  let code (u : Fin N) := compactProfileCode B (List.ofFn root) u
  let hit (u : Fin N) := PinnedDegreeProfile.indicator ((code u).testBit 0)
  let test (u : Fin N) := PinnedDegreeProfile.indicator (code u == profile)
  let f (u v : Fin N) := sign * PinnedDegreeProfile.pivotProfileTerm t inner (hit u) (test u) (test v)
  have hbit (u : Fin N) : (code u).testBit 0 = rootProfile B root u 0 := by
    change (compactProfileCode B (List.ofFn root) u).testBit 0 = _
    rw [compactProfileCode_ofFn, profileCode, testBit_encodeMask]
    simp [rootProfile]
  have step (e : Fin 2 ↪ ↥(Set.range root)ᶜ) :
      PinnedDegreeProfile.pivotProfileRaw n delta word profile sign
          (sample B ((executableSplit (k + 1) 2 (Fin N)).symm ⟨root, e⟩)) = f (e 0).1 (e 1).1 := by
    let z := (executableSplit (k + 1) 2 (Fin N)).symm ⟨root, e⟩
    have hz : splitSample (k + 1) 2 (Fin N) z = ⟨root, e⟩ :=
      (executableSplit (k + 1) 2 (Fin N)).apply_symm_apply _
    have hroot : (Fin.castAddEmb 2).trans z = root := by rw [← splitSample_fst, hz]
    have hy (i : Fin 2) : z (Fin.natAdd (k + 1) i) = (e i).1 := by
      rw [← splitSample_snd_val, hz]
    have eqRoot : sample B root = matrix (k + 1) word := funext fun i => funext (hm i)
    have ha : rootMatches word (matrix (k + 1) word) := fun _ _ => rfl
    change PinnedDegreeProfile.pivotProfileRaw n delta word profile sign (sample B z) = _
    have hey (u : Fin N) :
        test u = PinnedDegreeProfile.indicator (profileCode (rootProfile B root u) == profile) := by
      simp only [test, code, compactProfileCode_ofFn]
    simp only [PinnedDegreeProfile.pivotProfileRaw, sample_sample, rootProfile_sample,
      hroot, eqRoot, hy, if_pos ha, f, t, inner, hit, hey, hbit]
  have hU : U = {x, y} := by
    ext v
    change v ∈ unusedVertices root ↔ _
    rw [← compactOutside_eq root]
    change v ∈ compactOutside (List.ofFn root) ↔ _
    rw [hxy]
    simp
  have total : rootedSampleTerm B root (PinnedDegreeProfile.pivotProfileRaw n delta word profile sign) =
      orderedPairSum U f := by
    let _ := unusedFintype root
    unfold rootedSampleTerm
    rw [sumSamples_eq]
    let into : ↥(Set.range root)ᶜ ≃ U :=
      Equiv.subtypeEquivProp (by ext v; exact (mem_unusedVertices root v).symm)
    let shift := Equiv.embeddingCongr (Equiv.refl (Fin 2)) into
    rw [orderedPairSum_eq_embeddingSum]
    calc
      _ = ∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, f (e 0).1 (e 1).1 :=
        sum_congr rfl fun e _ => step e
      _ = _ := shift.sum_comp (fun e => f (e 0).1 (e 1).1)
  rw [total, hU]
  have hrev : y ≠ x := hne.symm
  simp only [PinnedProfileRow.pairValue, twoOutsideKey, hxy]
  simp [orderedPairSum, hne, hrev, f, t, inner,
    hit, test, code, mul_add]

theorem PinnedProfileRow.pairValue_eq_sample {k n delta word : ℕ} (kind : PinnedProfileRow)
    (B : AdjMatrix ((k + 1) + 2)) (root : Fin (k + 1) ↪ Fin ((k + 1) + 2))
    (hm : Matches B (matrix (k + 1) word) root) :
    kind.pairValue n delta k word (twoOutsideKey B (List.ofFn root)) =
      rootedSampleTerm B root (kind.rawAt n delta k word) := by
  cases kind with
  | cut rootColors outerColors undecided =>
    let row : PairScoredRow n (k + 1) 0 0 word := .ofCut word rootColors outerColors undecided
    have h := row.correct B root hm
    change row.evaluate (twoOutsideKey B (List.ofFn root)) =
      rootedSampleTerm B root (PinnedProfileRow.rawAt n delta k word (.cut rootColors outerColors undecided))
    rw [h]
    change (((k + 1 + 2 - (k + 1 + 2)).descFactorial (k + 1 + 2 - (k + 1 + 2))) : ℤ) *
      compactCutTerm B (List.ofFn root) (matrix (k + 1) word) rootColors outerColors
        undecided (n - (k + 1) : ℕ) 52 = _
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    rw [compactCutTerm_eq, profiledCutTerm_eq _ _ _ hm, rootedColorTerm_eq_sample _ _ _ _ _ _ _ hm]
    rfl
  | moment weights =>
    let row : PairScoredRow n (k + 1) 0 0 word := .ofMoment word weights
    have h := row.correct B root hm
    change row.evaluate (twoOutsideKey B (List.ofFn root)) =
      rootedSampleTerm B root (PinnedProfileRow.rawAt n delta k word (.moment weights))
    rw [h]
    change (((k + 1 + 2 - (k + 1 + 2)).descFactorial (k + 1 + 2 - (k + 1 + 2))) : ℤ) *
      compactMomentOneTerm n B (List.ofFn root)
      (fun a b => (weights.lookup a).getD 0 * (weights.lookup b).getD 0) = _
    simp only [Nat.sub_self, Nat.descFactorial_zero, Nat.cast_one, one_mul]
    rw [compactMomentOneTerm_eq, blockRootExec_eq_pairs]
    change _ = rootedSampleTerm B root (conditionedMomentExec (r := 1) (h := 2) n
      (by decide) (fun H => ∀ i j, H i j = matrix (k + 1) word i j) (smallFlagWeight weights))
    rw [← rootedMomentTerm_eq_sample n B (matrix (k + 1) word) (smallFlagWeight weights) root hm]
    rw [rootedMomentTerm_eq_pairs]
    rfl
  | degreeProfile profile sign =>
    exact pairValue_degree (n := n) (delta := delta) (profile := profile) sign B root hm

/-- Evaluate a group once for each distinct pair of exterior profiles. -/
def pinnedPairScore {k : ℕ} (n delta word : ℕ) (rows : List (ℕ × PinnedProfileRow))
    (B : AdjMatrix (k + 3)) : ℤ :=
  let keys := (pinnedCompactRootLists B (matrix (k + 1) word) 0).map (twoOutsideKey B)
  aggregateByKey keys (fun key =>
    (rows.map fun (w, row) => (w : ℤ) * row.pairValue n delta k word key).sum)

theorem pinnedPairSum_eq {k : ℕ} (n delta word : ℕ) (row : PinnedProfileRow)
    (B : AdjMatrix (k + 3)) :
    ((pinnedCompactRootLists B (matrix (k + 1) word) 0).map fun root =>
      row.pairValue n delta k word (twoOutsideKey B root)).sum =
        pinnedSampleSum 0 (fun e => row.rawAt n delta k word (sample B e)) := by
  rw [sum_pinnedCompactRootLists, ← pinnedRootedSumSamples_eq B (matrix (k + 1) word) 0
    (row.rawAt n delta k word)]
  · unfold pinnedRootedSumSamples
    apply sum_congr rfl
    intro root _
    by_cases hp : root.1 0 = 0
    · simp only [hp, if_true]
      exact row.pairValue_eq_sample B root.1 root.2
    · simp [hp]
  · intro H hm
    have hw : ¬ rootMatches word (sample H (Fin.castAddEmb 2)) := hm
    cases row <;> simp only [PinnedProfileRow.rawAt, conditionedExpectedCut, conditionedMomentExec,
      conditionedMoment, PinnedDegreeProfile.pivotProfileRaw, if_neg hw, if_neg hm]

def pinnedPairGraphRows {k : ℕ} (n lo hi delta word : ℕ) (rows : List (ℕ × PinnedProfileRow)) :
    List (ℕ × PinnedGraphRow n (k + 2) lo hi delta) :=
  rows.map fun (w, row) => (w, row.toGraphRow (le_refl (k + 2)) word)

theorem pinnedPairGraphScore_eq {k : ℕ} (n lo hi delta word : ℕ)
    (rows : List (ℕ × PinnedProfileRow)) (B : AdjMatrix (k + 3)) :
    pinnedPairScore n delta word rows B =
      pinnedCertifiedScore (pinnedPairGraphRows (k := k) n lo hi delta word rows) B := by
  rw [← pinnedCertifiedScoreExec_eq]
  simp only [pinnedPairScore, aggregateByKey_eq, List.map_map, Function.comp_def]
  have distrib (roots : List (List (Fin (k + 3)))) (f g : List (Fin (k + 3)) → ℤ) (s : ℤ) :
      (roots.map fun x => s * f x + g x).sum =
        s * (roots.map f).sum + (roots.map g).sum := by
    induction roots with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, ih]
      ring
  induction rows with
  | nil => simp [pinnedPairGraphRows, pinnedCertifiedScoreExec]
  | cons p rows ih =>
    obtain ⟨w, row⟩ := p
    simp only [pinnedPairGraphRows, pinnedCertifiedScoreExec, List.map_cons, List.map_map,
      List.sum_cons, Function.comp_def] at ih ⊢
    rw [distrib _ _ _ w, ih, pinnedPairSum_eq]
    rw [pinnedSumSamples_eq]
    cases row <;> simp [PinnedProfileRow.toGraphRow, PinnedProfileRow.rawAt,
      PinnedGraphRow.ofCutCodes, PinnedGraphRow.ofMomentOne, PinnedGraphRow.ofPivotProfile, cutColor]

end Erdos23Enumeration
