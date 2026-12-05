import TwoOutsideReplay

/-! A quadratic gap row for an integer-valued root profile. -/
namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

private def profileGapPair (R offset x y : ℤ) : ℤ :=
  offset * (offset - 1) + R * ((2 * offset - 1) * x + x * x) + R * (R - 1) * x * y

private def profileGapAggregate (S D Q R offset : ℤ) : ℤ :=
  S * (S - 1) * (offset * (offset - 1)) + R * (S - 1) * ((2 * offset - 1) * D + Q) +
    R * (R - 1) * (D * D - Q)

private theorem sum_profileGapPair {V : Type*} [DecidableEq V]
    (s : Finset V) (z : V → ℤ) (R offset : ℤ) :
    orderedPairSum s (fun x y => profileGapPair R offset (z x) (z y)) =
      profileGapAggregate s.card (∑ x ∈ s, z x) (∑ x ∈ s, z x * z x) R offset := by
  let S : ℤ := s.card
  let D : ℤ := ∑ x ∈ s, z x
  let Q : ℤ := ∑ x ∈ s, z x * z x
  have hcard (x : V) (hx : x ∈ s) : ((s.erase x).card : ℤ) = S - 1 := by
    have hs := card_erase_of_mem hx
    have hp : 0 < s.card := card_pos.2 ⟨x, hx⟩
    dsimp [S]
    omega
  have herase (x : V) (hx : x ∈ s) : (∑ y ∈ s.erase x, z y) = D - z x := by
    have hz := sum_erase_add s z hx
    dsimp [D]
    omega
  change _ = profileGapAggregate S D Q R offset
  unfold orderedPairSum
  calc
    _ = ∑ x ∈ s, ((S - 1) * (offset * (offset - 1)) +
        (R * (S - 1) * (2 * offset - 1)) * z x + R * (S - 1) * (z x * z x) +
        (R * (R - 1) * D) * z x - R * (R - 1) * (z x * z x)) := by
      apply sum_congr rfl
      intro x hx
      simp only [profileGapPair, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [hcard x hx, herase x hx]
      ring
    _ = _ := by
      simp only [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      change S * ((S - 1) * (offset * (offset - 1))) +
        R * (S - 1) * (2 * offset - 1) * D + R * (S - 1) * Q +
        R * (R - 1) * D * D - R * (R - 1) * Q = _
      unfold profileGapAggregate
      ring

private def profileGapValue (c : ℕ → ℤ) (B : AdjMatrix h) (root : Fin k ↪ Fin h) (x : Fin h) : ℤ :=
  c (profileCode (rootProfile B root x))

private def profileGapRaw (n word : ℕ) (offset : ℤ) (c : ℕ → ℤ) (B : AdjMatrix (k + 2)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k)
  if rootMatches word (sample B root) then
    profileGapPair (n - k : ℕ) offset (profileGapValue c B root (Fin.natAdd k 0))
      (profileGapValue c B root (Fin.natAdd k 1))
  else 0

private def profileGapRootTerm (n : ℕ) (offset : ℤ) (c : ℕ → ℤ)
    (B : AdjMatrix h) (root : Fin k ↪ Fin h) : ℤ :=
  let U := unusedVertices root
  let z := profileGapValue c B root
  profileGapAggregate U.card (∑ x ∈ U, z x) (∑ x ∈ U, z x * z x) (n - k : ℕ) offset

private theorem profileGapRootTerm_eq (n word : ℕ) (offset : ℤ) (c : ℕ → ℤ)
    (B : AdjMatrix h) (root : Fin k ↪ Fin h) (hm : Matches B (matrix k word) root) :
    profileGapRootTerm n offset c B root = rootedSampleTerm B root (profileGapRaw n word offset c) := by
  let U := unusedVertices root
  let _ := unusedFintype root
  let into : ↥(Set.range root)ᶜ ≃ U :=
    Equiv.subtypeEquivProp (by ext x; exact (mem_unusedVertices root x).symm)
  let shift := Equiv.embeddingCongr (Equiv.refl (Fin 2)) into
  let pair (x y : Fin h) := profileGapPair (n - k : ℕ) offset
    (profileGapValue c B root x) (profileGapValue c B root y)
  unfold rootedSampleTerm profileGapRootTerm
  rw [sumSamples_eq, ← sum_profileGapPair, orderedPairSum_eq_embeddingSum]
  calc
    _ = ∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, pair (e 0).1 (e 1).1 :=
      (shift.sum_comp (fun e => pair (e 0).1 (e 1).1)).symm
    _ = _ := by
      apply sum_congr rfl
      intro dst _
      let e := (executableSplit k 2 (Fin h)).symm ⟨root, dst⟩
      have hroot : (Fin.castAddEmb 2).trans e = root := by
        rw [← splitSample_fst]
        exact congrArg Sigma.fst ((executableSplit k 2 (Fin h)).apply_symm_apply ⟨root, dst⟩)
      have houter (i : Fin 2) : e (Fin.natAdd k i) = (dst i).1 := by
        rw [← splitSample_snd_val]
        exact congrArg (fun p : Σ t : Fin k ↪ Fin h, Fin 2 ↪ ↥(Set.range t)ᶜ => (p.2 i).1)
          ((executableSplit k 2 (Fin h)).apply_symm_apply ⟨root, dst⟩)
      have hp : rootMatches word (sample (sample B e) (Fin.castAddEmb 2)) := by
        rw [sample_sample, hroot]
        exact hm
      change _ = profileGapRaw n word offset c (sample B e)
      simp only [profileGapRaw, hp, if_pos, pair, profileGapValue, rootProfile_sample, hroot, houter]

private theorem profileGapRaw_nonneg {n : ℕ} (word : ℕ) (offset : ℤ) (c : ℕ → ℤ)
    (A : AdjMatrix n) : 0 ≤ ∑ e : Fin (k + 2) ↪ Fin n, profileGapRaw n word offset c (sample A e) := by
  rw [← sumSamples_eq, ← rootedSumSamples_eq A (matrix k word)]
  · unfold rootedSumSamples
    apply sum_nonneg
    intro root _
    rw [← profileGapRootTerm_eq n word offset c A root.1 root.2]
    have hcard : (unusedVertices root.1).card = n - k := by
      let _ := unusedFintype root.1
      have hsize := Fintype.card_of_subtype
        (p := fun x => x ∈ (Set.range root.1)ᶜ) (unusedVertices root.1) (mem_unusedVertices root.1)
      rw [← hsize, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    let R : ℤ := (n - k : ℕ)
    let z := profileGapValue c A root.1
    let D : ℤ := ∑ x ∈ unusedVertices root.1, z x
    let Q : ℤ := ∑ x ∈ unusedVertices root.1, z x * z x
    change 0 ≤ profileGapAggregate _ D Q R offset
    rw [hcard]
    have hfactor : profileGapAggregate R D Q R offset =
        (R * (R - 1)) * ((D + offset) * (D + offset - 1)) := by
      unfold profileGapAggregate
      ring
    change 0 ≤ profileGapAggregate R D Q R offset
    rw [hfactor]
    have pair_nonneg (y : ℤ) : 0 ≤ y * (y - 1) := by
      by_cases hy : y ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hy (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg (pair_nonneg R) (pair_nonneg (D + offset))
  · intro B hm
    have hh : ¬ rootMatches word (sample B (Fin.castAddEmb 2)) := hm
    simp [profileGapRaw, hh]

/-- A conditioned gap row for the sum of integer profile contributions plus a constant. -/
def RootedGraphRow.ofIntegerProfileGap {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (offset : ℤ) (contribution : ℕ → ℤ) : RootedGraphRow n h lo hi where
  rootOrder := k
  outerOrder := 2
  word := word
  fits := fit
  raw := profileGapRaw n word offset contribution
  nonnegative A _ := profileGapRaw_nonneg word offset contribution A
  zero B hb := by simp [profileGapRaw, hb]
  evaluateAt := profileGapRootTerm n offset contribution
  evaluate_eq B := by
    unfold rootedSumSamples
    apply sum_congr rfl
    intro root _
    exact profileGapRootTerm_eq n word offset contribution B root.1 root.2

theorem RootedGraphRow.integerProfileGap_nonnegative {n h lo hi k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (offset : ℤ) (contribution : ℕ → ℤ) (A : AdjMatrix n) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n,
      (RootedGraphRow.ofIntegerProfileGap (n := n) (lo := lo) (hi := hi)
        fit word offset contribution).raw (sample A e) :=
  profileGapRaw_nonneg word offset contribution A

/-- Evaluate the same gap using the two cached profile codes. -/
def PairScoredRow.ofIntegerProfileGap {n k lo hi : ℕ} (word : ℕ) (offset : ℤ)
    (contribution : ℕ → ℤ) : PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofIntegerProfileGap (le_refl (k + 2)) word offset contribution, rfl, rfl⟩
  evaluate key :=
    let x := contribution key.left
    let y := contribution key.right
    profileGapAggregate 2 (x + y) (x * x + y * y) (n - k : ℕ) offset
  correct B root _ := by
    obtain ⟨x,y,hxy,_⟩ := compactOutside_pair root
    have sumValue (f : Fin (k + 2) → ℤ) : ∑ z ∈ unusedVertices root, f z = f x + f y := by
      rw [← compactOutside_eq root]
      change ((compactOutside (List.ofFn root)).map f).sum = _
      simp [hxy]
    have size : (unusedVertices root).card = 2 := by
      rw [← compactOutside_eq root]
      change (compactOutside (List.ofFn root)).length = 2
      simp [hxy]
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      profileGapRootTerm n offset contribution B root
    simp only [twoOutsideKey, hxy, compactProfileCode_ofFn, profileGapRootTerm, Nat.sub_self,
      Nat.descFactorial_zero, Nat.cast_one, one_mul, size, sumValue, profileGapValue, Nat.cast_ofNat]

end Erdos23Enumeration
