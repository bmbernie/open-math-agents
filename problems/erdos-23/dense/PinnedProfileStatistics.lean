import PinnedRootedSum

/-! Evaluate a pinned degree row from three counts on the unused vertices. -/

namespace Erdos23Enumeration.PinnedDegreeProfile

open Finset Erdos23Finite

def compactPivotProfileTerm {h k : ℕ} (n delta target : ℕ) (P : AdjMatrix (k + 1))
    (A : AdjMatrix h) (root : List (Fin h)) (sign : ℤ) : ℤ :=
  let outside := compactOutside root
  let code := compactProfileCode A root
  let neighbor (x : Fin h) := indicator ((code x).testBit 0)
  let matching (x : Fin h) := indicator (code x == target)
  sign * pivotProfileAggregate (n - (k + 1) : ℕ) outside.length ((degree P 0 : ℤ) - delta)
    (outside.map neighbor).sum (outside.map matching).sum
    (outside.map fun x => neighbor x * matching x).sum

theorem compactPivotProfileTerm_eq {h k : ℕ} (fit : k + 3 ≤ h) (n delta word target : ℕ)
    (A : AdjMatrix h) (root : Fin (k + 1) ↪ Fin h)
    (hm : Matches A (matrix (k + 1) word) root) (sign : ℤ) :
    compactPivotProfileTerm n delta target (matrix (k + 1) word) A (List.ofFn root) sign =
      rootedSampleTerm A root (pivotProfileRaw n delta word target sign) := by
  let _ := unusedFintype root
  let W := ↥(Set.range root)ᶜ
  let a (x : Fin h) := indicator ((compactProfileCode A (List.ofFn root) x).testBit 0)
  let b (x : Fin h) := indicator (compactProfileCode A (List.ofFn root) x == target)
  let t : ℤ := (n - (k + 1) : ℕ)
  let inside : ℤ := (degree (matrix (k + 1) word) 0 : ℤ) - delta
  have hbit (x : Fin h) : (profileCode (rootProfile A root x)).testBit 0 =
      rootProfile A root x 0 := by
    rw [profileCode, testBit_encodeMask]
    simp
  have innerEq (e : Fin 2 ↪ W) :
      pivotProfileRaw n delta word target sign
          (sample A ((executableSplit (k + 1) 2 (Fin h)).symm ⟨root, e⟩)) =
        sign * pivotProfileTerm t inside (a (e 0).1) (b (e 0).1) (b (e 1).1) := by
    let z := (executableSplit (k + 1) 2 (Fin h)).symm ⟨root, e⟩
    have hz : splitSample (k + 1) 2 (Fin h) z = ⟨root, e⟩ :=
      (executableSplit (k + 1) 2 (Fin h)).apply_symm_apply _
    have hroot : (Fin.castAddEmb 2).trans z = root := by rw [← splitSample_fst, hz]
    have hout (i : Fin 2) : z (Fin.natAdd (k + 1) i) = (e i).1 := by
      rw [← splitSample_snd_val, hz]
    have eqRoot : sample A root = matrix (k + 1) word := funext fun i => funext (hm i)
    have hw : rootMatches word (matrix (k + 1) word) := fun _ _ => rfl
    change pivotProfileRaw n delta word target sign (sample A z) = _
    simp only [pivotProfileRaw, sample_sample, rootProfile_sample, hroot, eqRoot, hout, if_pos hw,
      t, inside, a, b, compactProfileCode_ofFn, hbit]
  have hlen : (compactOutside (List.ofFn root)).length = Fintype.card W := by
    change (⟨compactOutside (List.ofFn root), compactOutside_nodup _⟩ : Finset (Fin h)).card = _
    rw [compactOutside_eq]
    exact (@Fintype.card_of_subtype (Fin h) (fun x => x ∈ (Set.range root)ᶜ)
      (unusedVertices root) (mem_unusedVertices root) (unusedFintype root)).symm
  have hcard : 1 ≤ Fintype.card W := by
    classical
    have hs : Fintype.card W = h - (k + 1) := by
      simp only [W, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin]
    omega
  unfold rootedSampleTerm
  rw [sumSamples_eq]
  change sign * pivotProfileAggregate t (compactOutside (List.ofFn root)).length inside
    ((compactOutside (List.ofFn root)).map a).sum ((compactOutside (List.ofFn root)).map b).sum
    ((compactOutside (List.ofFn root)).map (fun x => a x * b x)).sum =
      ∑ e : Fin 2 ↪ W, _
  simp_rw [innerEq]
  rw [hlen, sum_compactOutside, sum_compactOutside, sum_compactOutside, ← mul_sum,
    sum_pivotProfileTerm_eq t inside (fun x : W => a x.1) (fun x : W => b x.1) hcard]

theorem sum_compactPivotProfileTerm_eq {h k : ℕ} (fit : k + 3 ≤ h) (n delta word target : ℕ)
    (A : AdjMatrix h) (pivot : Fin h) (sign : ℤ) :
    (((pinnedCompactRootLists A (matrix (k + 1) word) pivot).map fun root =>
      compactPivotProfileTerm n delta target (matrix (k + 1) word) A root sign).sum) =
      pinnedSampleSum (h := k + 2) pivot
        (fun e => pivotProfileRaw n delta word target sign (sample A e)) := by
  rw [sum_pinnedCompactRootLists, ← pinnedRootedSumSamples_eq A (matrix (k + 1) word) pivot
    (pivotProfileRaw n delta word target sign)]
  · unfold pinnedRootedSumSamples
    apply sum_congr rfl
    intro root _
    by_cases hp : root.1 0 = pivot
    · simpa only [hp, if_true] using compactPivotProfileTerm_eq fit n delta word target A
        root.1 root.2 sign
    · simp [hp]
  · intro H hm
    have hw : ¬ rootMatches word (sample H (Fin.castAddEmb 2)) := hm
    simp only [pivotProfileRaw, if_neg hw]

end Erdos23Enumeration.PinnedDegreeProfile
