import PentagonProfiles
import TwoOutsideReplay
import Mathlib.Tactic

/-! A nonnegative quadratic form on five nonnegative profile counts. -/

namespace Erdos23Enumeration

open Finset

/-- The Horn form for a pentagon is nonnegative on nonnegative inputs. -/
theorem hornFive_nonnegative (a b c d e : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e) :
    0 ≤ (a + b + c + d + e) ^ 2 - 4 * (a * b + b * c + c * d + d * e + e * a) := by
  rcases le_total d e with h | h
  · have shifted : a * b + b * c + c * d + d * e + e * a ≤
        (a + c + d) * (b + e) := by
      nlinarith only [mul_nonneg hc (sub_nonneg.mpr h), mul_nonneg hd hb]
    nlinarith only [shifted, sq_nonneg ((a + c + d) - (b + e))]
  · have shifted : a * b + b * c + c * d + d * e + e * a ≤
        (a + c + e) * (b + d) := by
      nlinarith only [mul_nonneg ha (sub_nonneg.mpr h), mul_nonneg he hb]
    nlinarith only [shifted, sq_nonneg ((a + c + e) - (b + d))]

/-- Use zero for pairs with an unselected profile, and the Horn coefficient for selected pairs. -/
def hornCoefficient (label : ℕ → Option (Fin 5)) (a b : ℕ) : ℤ :=
  match label a, label b with
  | some x, some y => if cycleAdjacent x y then -1 else 1
  | _, _ => 0

theorem hornCoefficient_sum_nonnegative {ι : Type*} [Fintype ι] (profile : ι → ℕ)
    (label : ℕ → Option (Fin 5)) :
    0 ≤ ∑ x : ι, ∑ y : ι, hornCoefficient label (profile x) (profile y) := by
  classical
  let hit (i : Fin 5) (x : ι) : ℤ := if label (profile x) = some i then 1 else 0
  let count (i : Fin 5) : ℤ := ∑ x, hit i x
  let sign (i j : Fin 5) : ℤ := if cycleAdjacent i j then -1 else 1
  have expand (x y : ι) : hornCoefficient label (profile x) (profile y) =
      ∑ i : Fin 5, ∑ j : Fin 5, sign i j * hit i x * hit j y := by
    cases hx : label (profile x) <;> cases hy : label (profile y) <;>
      simp [hornCoefficient, hit, sign, hx, hy, mul_ite]
  have reordered : (∑ x : ι, ∑ y : ι, hornCoefficient label (profile x) (profile y)) =
      ∑ i : Fin 5, ∑ j : Fin 5, sign i j * count i * count j := by
    simp_rw [expand]
    let term (i j : Fin 5) (x y : ι) := sign i j * hit i x * hit j y
    change (∑ x : ι, ∑ y : ι, ∑ i : Fin 5, ∑ j : Fin 5, term i j x y) = _
    calc
      _ = ∑ x : ι, ∑ i : Fin 5, ∑ j : Fin 5, ∑ y : ι, term i j x y := by
        apply sum_congr rfl
        intro x _
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = ∑ i : Fin 5, ∑ j : Fin 5, ∑ x : ι, ∑ y : ι, term i j x y := by
        rw [sum_comm]
        apply sum_congr rfl
        intro i _
        rw [sum_comm]
      _ = _ := by simp only [term, count, ← mul_sum, ← sum_mul, mul_assoc]
  rw [reordered]
  have positive (i : Fin 5) : 0 ≤ count i :=
    sum_nonneg fun x _ => by unfold hit; split <;> norm_num
  have form (z : Fin 5 → ℤ) : (∑ i : Fin 5, ∑ j : Fin 5, sign i j * z i * z j) =
      (z 0 + z 1 + z 2 + z 3 + z 4)^2 -
        4 * (z 0 * z 1 + z 1 * z 2 + z 2 * z 3 + z 3 * z 4 + z 4 * z 0) := by
    simp [Fin.sum_univ_succ, sign, cycleAdjacent]
    ring
  rw [form]
  exact hornFive_nonnegative _ _ _ _ _ (positive 0) (positive 1) (positive 2) (positive 3)
    (positive 4)

open Erdos23Finite in
private def quadraticRaw (n word : ℕ) (coef : ℕ → ℕ → ℤ) (B : AdjMatrix (k + 2)) : ℤ :=
  let root := Fin.castAddEmb 2 (n := k)
  let tag (i : Fin 2) := profileCode (rootProfile B root (Fin.natAdd k i))
  let R : ℤ := (n - k : ℕ)
  if rootMatches word (sample B root) then
    R * coef (tag 0) (tag 0) + R * (R - 1) * coef (tag 0) (tag 1)
  else 0

open Erdos23Finite in
private def quadraticTerm (n : ℕ) (coef : ℕ → ℕ → ℤ) (B : AdjMatrix h)
    (root : Fin k ↪ Fin h) : ℤ :=
  let tag (x : Fin h) := profileCode (rootProfile B root x)
  let R : ℤ := (n - k : ℕ)
  orderedPairSum (unusedVertices root) fun x y =>
    R * coef (tag x) (tag x) + R * (R - 1) * coef (tag x) (tag y)

open Erdos23Finite in
private theorem quadraticRaw_root_eq (n word : ℕ) (coef : ℕ → ℕ → ℤ) (B : AdjMatrix h)
    (root : Fin k ↪ Fin h) (matchRoot : Matches B (matrix k word) root) :
    rootedSampleTerm B root (quadraticRaw n word coef) = quadraticTerm n coef B root := by
  classical
  let U := unusedVertices root
  let tag (x : Fin h) := profileCode (rootProfile B root x)
  let R : ℤ := (n - k : ℕ)
  let value (x y : Fin h) := R * coef (tag x) (tag x) + R * (R - 1) * coef (tag x) (tag y)
  let _ := unusedFintype root
  let iso : ↥(Set.range root)ᶜ ≃ U :=
    Equiv.subtypeEquivProp (by ext x; exact (mem_unusedVertices root x).symm)
  let shift := Equiv.embeddingCongr (Equiv.refl (Fin 2)) iso
  change _ = orderedPairSum U value
  unfold rootedSampleTerm
  rw [sumSamples_eq, orderedPairSum_eq_embeddingSum]
  calc
    _ = ∑ e : Fin 2 ↪ ↥(Set.range root)ᶜ, value (e 0).1 (e 1).1 := by
      apply sum_congr rfl
      intro extension _
      let e := (executableSplit k 2 (Fin h)).symm ⟨root, extension⟩
      have hroot : (Fin.castAddEmb 2).trans e = root := by
        rw [← splitSample_fst]
        exact congrArg Sigma.fst
          ((executableSplit k 2 (Fin h)).apply_symm_apply ⟨root, extension⟩)
      have outer (i : Fin 2) : e (Fin.natAdd k i) = (extension i).1 := by
        rw [← splitSample_snd_val]
        exact congrArg (fun p : Σ t : Fin k ↪ Fin h, Fin 2 ↪ ↥(Set.range t)ᶜ => (p.2 i).1)
          ((executableSplit k 2 (Fin h)).apply_symm_apply ⟨root, extension⟩)
      have matched : rootMatches word (sample (sample B e) (Fin.castAddEmb 2)) := by
        rw [sample_sample, hroot]
        exact matchRoot
      change quadraticRaw n word coef (sample B e) = _
      simp only [quadraticRaw, matched, if_pos, rootProfile_sample, hroot, outer, value, tag, R]
    _ = _ := shift.sum_comp fun e => value (e 0).1 (e 1).1

open Erdos23Finite in
private theorem quadraticRaw_nonneg {k n : ℕ} (word : ℕ) (label : ℕ → Option (Fin 5))
    (A : AdjMatrix n) :
    0 ≤ ∑ e : Fin (k + 2) ↪ Fin n, quadraticRaw n word (hornCoefficient label) (sample A e) := by
  classical
  rw [← sumSamples_eq, ← rootedSumSamples_eq A (matrix k word)]
  · unfold rootedSumSamples
    apply sum_nonneg
    intro r _
    let root := r.1
    let U := unusedVertices root
    let tag (x : Fin n) := profileCode (rootProfile A root x)
    let C (x y : Fin n) := hornCoefficient label (tag x) (tag y)
    let R : ℤ := (n - k : ℕ)
    let value (x y : Fin n) := R * C x x + R * (R - 1) * C x y
    let _ := unusedFintype root
    have hsize : U.card = n - k := by
      rw [← Fintype.card_of_subtype (p := fun x => x ∈ (Set.range root)ᶜ) U
          (mem_unusedVertices root),
        Fintype.card_compl_set, Fintype.card_range, Fintype.card_fin, Fintype.card_fin]
    change 0 ≤ rootedSampleTerm A root (quadraticRaw n word (hornCoefficient label))
    rw [quadraticRaw_root_eq n word _ A root r.2]
    change 0 ≤ orderedPairSum U value
    have splitPair : orderedPairSum U value = R * (R - 1) * ∑ x ∈ U, ∑ y ∈ U, C x y := by
      rw [orderedPairSum, mul_sum]
      apply sum_congr rfl
      intro x hx
      have eraseSize : ((U.erase x).card : ℤ) = R - 1 := by
        have count := card_erase_of_mem hx
        have pos := card_pos.mpr ⟨x, hx⟩
        dsimp [R]
        omega
      have restore := sum_erase_add U (C x) hx
      simp only [value, sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      rw [eraseSize, ← restore]
      ring
    have positive : 0 ≤ ∑ x ∈ U, ∑ y ∈ U, C x y := by
      simp only [← sum_coe_sort U]
      exact hornCoefficient_sum_nonnegative (fun x : U => tag x.1) label
    rw [splitPair]
    have factor : 0 ≤ R * (R - 1) := by
      by_cases hz : n - k = 0
      · simp [R, hz]
      · apply mul_nonneg (by dsimp [R]; positivity)
        dsimp [R]
        omega
    exact mul_nonneg factor positive
  · intro B mismatch
    simp [quadraticRaw, show ¬ rootMatches word (sample B (Fin.castAddEmb 2)) from mismatch]

/-- A rooted Horn inequality obtained by sampling two vertices outside the root. -/
def RootedGraphRow.ofHornProfile {n h lo hi k : ℕ} (fit : k + 2 ≤ h)
    (word : ℕ) (label : ℕ → Option (Fin 5)) : RootedGraphRow n h lo hi where
  rootOrder := k
  outerOrder := 2
  word := word
  fits := fit
  raw := quadraticRaw n word (hornCoefficient label)
  nonnegative A _ := quadraticRaw_nonneg word label A
  zero B miss := by simp [quadraticRaw, miss]
  evaluateAt := quadraticTerm n (hornCoefficient label)
  evaluate_eq B := by
    unfold rootedSumSamples
    apply sum_congr rfl
    intro r _
    exact (quadraticRaw_root_eq n word _ B r.1 r.2).symm

open Erdos23Finite in
/-- Evaluate the rooted Horn row from the two extension profiles. -/
def PairScoredRow.ofHornProfile {n k lo hi : ℕ} (word : ℕ)
    (label : ℕ → Option (Fin 5)) : PairScoredRow n k lo hi word where
  supported := ⟨RootedGraphRow.ofHornProfile (le_refl (k + 2)) word label, rfl, rfl⟩
  evaluate key :=
    let R : ℤ := (n - k : ℕ)
    let C := hornCoefficient label
    R * (C key.left key.left + C key.right key.right) +
      R * (R - 1) * (C key.left key.right + C key.right key.left)
  correct B root _ := by
    obtain ⟨x, y, outside, distinct⟩ := compactOutside_pair root
    have hu : unusedVertices root = {x, y} := by
      rw [← compactOutside_eq root]
      ext z
      change z ∈ compactOutside (List.ofFn root) ↔ z ∈ ({x, y} : Finset _)
      simp [outside]
    change _ = ((k + 2 - (k + 2)).descFactorial (k + 2 - (k + 2)) : ℤ) *
      quadraticTerm n (hornCoefficient label) B root
    simp [quadraticTerm, twoOutsideKey, outside, compactProfileCode_ofFn, orderedPairSum,
      hu, distinct, Ne.symm distinct]
    ring

end Erdos23Enumeration
