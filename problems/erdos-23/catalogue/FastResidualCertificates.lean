import ProfileCertificate
import SparseRootedProfileCut
import ProfileBitsets

/-! Bitwise evaluation of independent profiles of a residual graph. -/

namespace Erdos23Catalogue.FastResidual

open Erdos23Enumeration

def lowerNeighbors (word n : ℕ) : ℕ :=
  (word >>> (n * (n - 1) / 2)) % 2 ^ n

theorem testBit_lowerNeighbors (word : ℕ) {n i : ℕ} (hi : i < n) :
    (lowerNeighbors word n).testBit i = adj word i n := by
  simp [lowerNeighbors, Nat.testBit_mod_two_pow, hi, adj, position, hi.ne,
    max_eq_right hi.le, min_eq_left hi.le]

theorem and_lowerNeighbors_eq_zero (word n p : ℕ) :
    (p &&& lowerNeighbors word n) = 0 ↔
      ∀ i < n, p.testBit i = true → adj word i n = false := by
  constructor
  · intro h i hi hp
    have he := congrArg (fun w : ℕ => w.testBit i) h
    simpa [Nat.testBit_and, hp, testBit_lowerNeighbors word hi] using he
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [Nat.testBit_and, testBit_lowerNeighbors word hi]
      cases hp : p.testBit i <;> simp [hp, h i hi]
    · simp [lowerNeighbors, Nat.testBit_mod_two_pow, hi]

def independentProfiles (word : ℕ) : ℕ → List ℕ
  | 0 => [0]
  | n + 1 =>
    let rest := independentProfiles word n
    let exclude := lowerNeighbors word n
    rest ++ (rest.filter fun p => (p &&& exclude) == 0).map (fun p => p + 2 ^ n)

theorem independentProfiles_eq (word n : ℕ) :
    independentProfiles word n = Erdos23Enumeration.independentProfiles word n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he (p : ℕ) : ((p &&& lowerNeighbors word n) == 0) =
        (List.range n).all (fun i => !p.testBit i || !adj word i n) := by
      apply Bool.eq_iff_iff.mpr
      rw [beq_iff_eq, and_lowerNeighbors_eq_zero, List.all_eq_true]
      constructor
      · intro h i hi
        cases hp : p.testBit i <;> simp [hp, h i (List.mem_range.1 hi)]
      · intro h i hi hp
        simpa [hp] using h i (List.mem_range.2 hi)
    simp only [independentProfiles, Erdos23Enumeration.independentProfiles, ih, he]


open Finset Erdos23Profile
open scoped BigOperators

private def ones6 (mask : ℕ) : ℕ :=
  (0x6554544354434332544343324332322154434332433232214332322132212110 >>>
    (4 * (mask % 64))) % 16



private theorem ones6_small : ∀ mask : Fin 64, ones6 mask.val = ones 6 mask.val := by
  decide +kernel

private theorem ones6_eq (mask : ℕ) : ones6 mask = ones 6 mask := by
  have hsmall : mask % 64 < 64 := Nat.mod_lt _ (by decide)
  have h := ones6_small ⟨mask % 64, hsmall⟩
  have hl : ones6 (mask % 64) = ones6 mask := by simp [ones6]
  have hr : ones 6 (mask % 64) = ones 6 mask := by
    simp only [ones_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    have hbit : (mask % 64).testBit i.val = mask.testBit i.val := by
      change (mask % (2 ^ 6)).testBit i.val = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [hbit]
  simpa only [hl, hr] using h

private def ones5 (mask : ℕ) : ℕ := ones6 (mask % 32)

private theorem ones5_small : ∀ mask : Fin 32, ones5 mask.val = ones 5 mask.val := by
  decide +kernel

private theorem ones5_eq (mask : ℕ) : ones5 mask = ones 5 mask := by
  have hsmall : mask % 32 < 32 := Nat.mod_lt _ (by decide)
  have h := ones5_small ⟨mask % 32, hsmall⟩
  have hl : ones5 (mask % 32) = ones5 mask := by simp [ones5]
  have hr : ones 5 (mask % 32) = ones 5 mask := by
    simp only [ones_eq_sum]
    refine sum_congr rfl fun i _ => ?_
    have hbit : (mask % 32).testBit i.val = mask.testBit i.val := by
      change (mask % (2 ^ 5)).testBit i.val = _
      rw [Nat.testBit_mod_two_pow, decide_eq_true i.isLt, Bool.true_and]
    rw [hbit]
  simpa only [hl, hr] using h

private def ones11 (mask : ℕ) : ℕ := ones6 mask + ones5 (mask >>> 6)

private theorem ones11_eq (mask : ℕ) : ones11 mask = ones 11 mask := by
  simp only [ones11, ones6_eq, ones5_eq, ones_eq_sum]
  change _ = ∑ i : Fin (6 + 5), if mask.testBit i.val then 1 else 0
  rw [Fin.sum_univ_add]
  simp [Nat.add_comm]

private def coefficient11 (row : Row 11) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(ones11 mask : ℤ)
  | .edgeUpper => ones11 mask
  | .degree i => Int.ofNat (if mask.testBit i.val then 1 else 0)
  | .cut colors => -(min (1 + ones11 (mask &&& ((2 ^ 11 - 1) ^^^ colors)))
      (ones11 (mask &&& colors)) : ℤ)

private theorem coefficient11_eq (row : Row 11) (mask : ℕ) :
    coefficient11 row mask = Erdos23Profile.coefficient row mask := by
  cases row <;> simp [coefficient11, Erdos23Profile.coefficient, ones11_eq, addedLoss]

private def countRow (t : ℕ) (f : ℕ → Bool) : ℕ := ((List.range t).filter f).length

private def countEdges (t : ℕ) (f : ℕ → ℕ → Bool) : ℕ :=
  ((List.range t).map (fun i => countRow t (f i))).sum / 2

private theorem sumRange (n : ℕ) (g : ℕ → ℕ) :
    ((List.range n).map g).sum = ∑ i : Fin n, g i.val := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, Fin.sum_univ_castSucc, ih]; simp

private theorem countRow_eq (t : ℕ) (f : ℕ → Bool) :
    countRow t f = ∑ i : Fin t, if f i.val then 1 else 0 := by
  induction t with
  | zero => simp [countRow]
  | succ t ih =>
    rw [countRow, List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc]
    change countRow t f + _ = _
    rw [ih]
    cases h : f t <;> simp [h]

private theorem countEdges_eq (t : ℕ) (f : ℕ → ℕ → Bool) :
    countEdges t f = orderedEdges (fun i j : Fin t => f i.val j.val) / 2 := by
  simp [countEdges, sumRange, countRow_eq, orderedEdges, degree]

/-- Verify the degree-11 branch using bitwise independent sets and a finite
population-count table for the eleven-bit profile masks. -/
def verifies11 (lo hi d beta word : ℕ) (rows : List (Row 11 × ℕ)) (lower : ℤ) : Bool :=
  let edge := adj word
  decide (combined rows
      (bound lo hi d beta (countEdges 11 edge) (fun i => countRow 11 (edge i.val))
        (fun colors => countEdges 11 (fun i j => edge i j && (colors.testBit i == colors.testBit j)))) <
    (d : ℤ) * lower) &&
  (independentProfiles word 11).all (fun mask =>
    decide (lower ≤ combined rows (fun row => coefficient11 row mask)))

theorem verifies_of_verifies11 {lo hi d beta word : ℕ} {rows : List (Row 11 × ℕ)} {lower : ℤ}
    (h : verifies11 lo hi d beta word rows lower = true) :
    verifies lo hi d beta word rows lower := by
  simp only [verifies11, Bool.and_eq_true, decide_eq_true_eq, independentProfiles_eq,
    coefficient11_eq, countEdges_eq, countRow_eq] at h
  refine ⟨?_, ?_⟩
  · intro mask hI
    have hm := List.all_eq_true.1 h.2 mask.val (mem_independentProfiles mask.isLt hI)
    exact of_decide_eq_true hm
  · exact h.1

private def ones12 (mask : ℕ) : ℕ := ones6 mask + ones6 (mask >>> 6)

private theorem ones12_eq (mask : ℕ) : ones12 mask = ones 12 mask := by
  simp only [ones12, ones6_eq, ones_eq_sum]
  change _ = ∑ i : Fin (6 + 6), if mask.testBit i.val then 1 else 0
  rw [Fin.sum_univ_add]
  simp [Nat.add_comm]

private def coefficient12 (row : Row 12) (mask : ℕ) : ℤ :=
  match row with
  | .edgeLower => -(ones12 mask : ℤ)
  | .edgeUpper => ones12 mask
  | .degree i => Int.ofNat (if mask.testBit i.val then 1 else 0)
  | .cut colors => -(min (1 + ones12 (mask &&& ((2 ^ 12 - 1) ^^^ colors)))
      (ones12 (mask &&& colors)) : ℤ)

private theorem coefficient12_eq (row : Row 12) (mask : ℕ) :
    coefficient12 row mask = Erdos23Profile.coefficient row mask := by
  cases row <;> simp [coefficient12, Erdos23Profile.coefficient, ones12_eq, addedLoss]

/-- Verify a recorded list of dominating independent profiles with a packed
coverage check before evaluating the arithmetic certificate on the list. -/
def verifiesSaturated12FromList (lo hi d beta word : ℕ) (profiles : List ℕ)
    (rows : List (Row 12 × ℕ)) (lower : ℤ) : Bool :=
  let edge := adj word
  (ProfileBitsets.covers word profiles &&
    decide (combined rows
      (bound lo hi d beta (countEdges 12 edge) (fun i => countRow 12 (edge i.val))
        (fun colors => countEdges 12 (fun i j => edge i j && (colors.testBit i == colors.testBit j)))) <
      (d : ℤ) * lower)) &&
  profiles.all (fun mask => !(decide (2 ≤ ones12 mask ∧ ones12 mask < d)) ||
    decide (lower ≤ combined rows (fun row => coefficient12 row mask)))

theorem verifies_of_verifiesSaturated12FromList {lo hi d beta word : ℕ} {profiles : List ℕ}
    {rows : List (Row 12 × ℕ)} {lower : ℤ}
    (h : verifiesSaturated12FromList lo hi d beta word profiles rows lower = true) :
    RootedProfile.verifiesSaturated lo hi d beta word rows lower := by
  simp only [verifiesSaturated12FromList, Bool.and_eq_true, decide_eq_true_eq,
    coefficient12_eq, countEdges_eq, countRow_eq, ones12_eq] at h
  apply RootedProfile.verifiesSaturated_of_parts ?_ h.1.2
  intro mask hind hlo hhi hdom
  have hm := ProfileBitsets.mem_of_covers h.1.1 mask.isLt hind hdom
  have hv := List.all_eq_true.1 h.2 mask.val hm
  simpa [hlo, hhi] using hv

end Erdos23Catalogue.FastResidual
