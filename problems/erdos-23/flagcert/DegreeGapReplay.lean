import TwoOutsideReplay

/-! Integer root degree gaps give a finite quadratic certificate row. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

/-- A score on ordered outer vertices for the gap between consecutive integer degrees. -/
def degreeGapPair (R a : ℤ) (x y : Bool) : ℤ :=
  a * (a - 1) + 2 * a * R * (x.toNat : ℤ) +
    R * (R - 1) * (x.toNat : ℤ) * (y.toNat : ℤ)

private def degreeGapAggregate (S D R a : ℤ) : ℤ :=
  S * (S - 1) * (a * (a - 1)) + 2 * a * R * (S - 1) * D +
    R * (R - 1) * (D * (D - 1))

private theorem sum_degreeGapPair {V : Type*} [DecidableEq V]
    (s : Finset V) (b : V → Bool) (R a : ℤ) :
    orderedPairSum s (fun x y => degreeGapPair R a (b x) (b y)) =
      degreeGapAggregate (s.card : ℤ) (∑ x ∈ s, (b x).toNat) R a := by
  let z (x : V) : ℤ := (b x).toNat
  let S : ℤ := s.card
  let D : ℤ := ∑ x ∈ s, z x
  have hcard (x : V) (hx : x ∈ s) : ((s.erase x).card : ℤ) = S - 1 := by
    have hs := card_erase_of_mem hx
    have hp : 0 < s.card := card_pos.2 ⟨x, hx⟩
    dsimp [S]
    omega
  have herase (x : V) (hx : x ∈ s) : (∑ y ∈ s.erase x, z y) = D - z x := by
    have hz := sum_erase_add s z hx
    dsimp [D]
    omega
  have hbool (x : V) : z x * z x = z x := by cases hb : b x <;> simp [z, hb]
  have hquad (x : V) : z x * (D - z x) = (D - 1) * z x := by
    rw [mul_sub, hbool, sub_mul, one_mul, mul_comm (z x) D]
  change _ = degreeGapAggregate S D R a
  unfold orderedPairSum
  calc
    _ = ∑ x ∈ s, ((S - 1) * (a * (a - 1)) +
        (2 * a * R * (S - 1)) * z x + (R * (R - 1) * (D - 1)) * z x) := by
      apply sum_congr rfl
      intro x hx
      simp only [degreeGapPair, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [hcard x hx, herase x hx, mul_assoc (R * (R - 1)), hquad x]
      ring
    _ = _ := by
      simp only [degreeGapAggregate, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      change S * ((S - 1) * (a * (a - 1))) + (2 * a * R * (S - 1)) * D +
        (R * (R - 1) * (D - 1)) * D = _
      ring

private def degreeOffset (P : AdjMatrix k) (vertex : Fin k) (gap : ℕ) : ℤ :=
  (∑ i, (P vertex i).toNat : ℕ) - (gap : ℤ)

private def degreeGapRaw (n word : ℕ) (vertex : Fin k) (gap : ℕ)
    (B : AdjMatrix (k + 2)) : ℤ :=
  if rootMatches word (sample B (Fin.castAddEmb 2)) then
    degreeGapPair (n - k : ℕ) (degreeOffset (matrix k word) vertex gap)
      (B (Fin.castAdd 2 vertex) (Fin.natAdd k 0)) (B (Fin.castAdd 2 vertex) (Fin.natAdd k 1))
  else 0

private def degreeGapRootTerm (n word : ℕ) (vertex : Fin k) (gap : ℕ)
    (B : AdjMatrix h) (root : Fin k ↪ Fin h) : ℤ :=
  let U := unusedVertices root
  degreeGapAggregate U.card (∑ x ∈ U, (B (root vertex) x).toNat) (n - k : ℕ)
    (degreeOffset (matrix k word) vertex gap)

private theorem degreeGapRootTerm_eq (n word : ℕ) (vertex : Fin k) (gap : ℕ)
    (B : AdjMatrix h) (root : Fin k ↪ Fin h) (hm : Matches B (matrix k word) root) :
    degreeGapRootTerm n word vertex gap B root =
      rootedSampleTerm B root (degreeGapRaw n word vertex gap) := by
  let U := unusedVertices root
  let _ := unusedFintype root
  let into : ↥(Set.range root)ᶜ ≃ U :=
    Equiv.subtypeEquivProp (by ext x; exact (mem_unusedVertices root x).symm)
  let shift := Equiv.embeddingCongr (Equiv.refl (Fin 2)) into
  let pair (x y : Fin h) := degreeGapPair (n - k : ℕ) (degreeOffset (matrix k word) vertex gap)
    (B (root vertex) x) (B (root vertex) y)
  unfold rootedSampleTerm degreeGapRootTerm
  rw [sumSamples_eq, ← sum_degreeGapPair U (fun x => B (root vertex) x), orderedPairSum_eq_embeddingSum]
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
      have houter (j : Fin 2) : e (Fin.natAdd k j) = (dst j).1 := by
        rw [← splitSample_snd_val]
        exact congrArg (fun p : Σ t : Fin k ↪ Fin h, Fin 2 ↪ ↥(Set.range t)ᶜ => (p.2 j).1)
          ((executableSplit k 2 (Fin h)).apply_symm_apply ⟨root, dst⟩)
      have hp : rootMatches word (sample (sample B e) (Fin.castAddEmb 2)) := by
        rw [sample_sample, hroot]
        exact hm
      have hv : e (Fin.castAdd 2 vertex) = root vertex := congrArg (fun f : Fin k ↪ Fin h => f vertex) hroot
      change _ = degreeGapRaw n word vertex gap (sample B e)
      simp only [degreeGapRaw, hp, if_pos, sample, houter, hv, pair]

private theorem degreeGapRaw_nonneg {n : ℕ} (word : ℕ) (vertex : Fin k) (gap : ℕ)
    (A : AdjMatrix n) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n, degreeGapRaw n word vertex gap (sample A e) := by
  rw [← sumSamples_eq, ← rootedSumSamples_eq A (matrix k word)]
  · unfold rootedSumSamples
    apply sum_nonneg
    intro root _
    rw [← degreeGapRootTerm_eq n word vertex gap A root.1 root.2]
    have hcard : (unusedVertices root.1).card = n - k := by
      let _ := unusedFintype root.1
      have hsize := Fintype.card_of_subtype
        (p := fun x => x ∈ (Set.range root.1)ᶜ) (unusedVertices root.1) (mem_unusedVertices root.1)
      rw [← hsize, Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    let R : ℤ := (n - k : ℕ)
    let a := degreeOffset (matrix k word) vertex gap
    let D : ℤ := ∑ x ∈ unusedVertices root.1, (A (root.1 vertex) x).toNat
    change 0 ≤ degreeGapAggregate _ D R a
    rw [hcard]
    have hfactor : degreeGapAggregate R D R a = (R * (R - 1)) * ((D + a) * (D + a - 1)) := by
      unfold degreeGapAggregate
      ring
    change 0 ≤ degreeGapAggregate R D R a
    rw [hfactor]
    have pair_nonneg (y : ℤ) : 0 ≤ y * (y - 1) := by
      by_cases hy : y ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hy (by omega)
      · exact mul_nonneg (by omega) (by omega)
    exact mul_nonneg (pair_nonneg R) (pair_nonneg (D + a))
  · intro B hm
    have hh : ¬ rootMatches word (sample B (Fin.castAddEmb 2)) := hm
    simp [degreeGapRaw, hh]

/-- A conditioned graph row for the quadratic degree gap at one root position. -/
def RootedGraphRow.ofDegreeGap {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (vertex : Fin k) (gap : ℕ) : RootedGraphRow n h lo hi where
  rootOrder := k
  outerOrder := 2
  word := word
  fits := fit
  raw := degreeGapRaw n word vertex gap
  nonnegative A _ := degreeGapRaw_nonneg word vertex gap A
  zero B hb := by simp [degreeGapRaw, hb]
  evaluateAt := degreeGapRootTerm n word vertex gap
  evaluate_eq B := by
    unfold rootedSumSamples
    apply sum_congr rfl
    intro root _
    exact degreeGapRootTerm_eq n word vertex gap B root.1 root.2

/-- Interpret the same quadratic gap as a graph row. -/
def GraphRow.ofDegreeGap {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (vertex : Fin k) (gap : ℕ) : GraphRow n h lo hi :=
  (RootedGraphRow.ofDegreeGap fit word vertex gap).graphRow

/-- Use the two profile bits to evaluate a quadratic gap row. -/
def PairScoredRow.ofDegreeGap {n k lo hi : ℕ} (word : ℕ) (vertex : Fin k) (gap : ℕ) :
    PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofDegreeGap (le_refl (k + 2)) word vertex gap, rfl, rfl⟩
  evaluate key :=
    degreeGapAggregate 2
      ((key.left.testBit vertex.val).toNat + (key.right.testBit vertex.val).toNat)
      (n - k : ℕ) (degreeOffset (matrix k word) vertex gap)
  correct B root _ := by
    obtain ⟨x, y, hxy, _⟩ := compactOutside_pair root
    have hbit (z : Fin (k + 2)) :
        (compactProfileCode B (List.ofFn root) z).testBit vertex.val = B (root vertex) z := by
      rw [compactProfileCode_ofFn, profileCode, testBit_encodeMask]
      simp [rootProfile, vertex.isLt]
    have hc : (unusedVertices root).card = 2 := by
      rw [← compactOutside_eq root]
      change (compactOutside (List.ofFn root)).length = 2
      simp [hxy]
    have hs : (∑ z ∈ unusedVertices root, ((B (root vertex) z).toNat : ℤ)) =
        ((B (root vertex) x).toNat : ℤ) + (B (root vertex) y).toNat := by
      rw [← compactOutside_eq root]
      change ((compactOutside (List.ofFn root)).map
        fun z => ((B (root vertex) z).toNat : ℤ)).sum = _
      simp [hxy]
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      degreeGapRootTerm n word vertex gap B root
    simp only [twoOutsideKey, hxy, hbit, degreeGapRootTerm, Nat.sub_self,
      Nat.descFactorial_zero, Nat.cast_one, one_mul, hc, hs]
    norm_cast


end Erdos23Enumeration
