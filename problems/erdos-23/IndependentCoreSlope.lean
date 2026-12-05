import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The arithmetic reduction for a thirteen-vertex complementary core. -/

namespace N5Reduction.IndependentCoreSlope

def minimumSquares (count total : ℕ) : ℕ :=
  let q := total / count
  let r := total % count
  count * q ^ 2 + r * (2 * q + 1)

open Finset

theorem minimumSquares_le {ι : Type*} (S : Finset ι) (d : ι → ℕ) :
    minimumSquares S.card (∑ i ∈ S, d i) ≤ ∑ i ∈ S, (d i)^2 := by
  let total := ∑ i ∈ S, d i
  let q := total / S.card
  let r := total % S.card
  have hdiv : (S.card : ℤ) * q + r = total := by
    exact_mod_cast Nat.div_add_mod total S.card
  have one (i : ι) : (2 * (q : ℤ) + 1) * (d i : ℤ) - q * (q + 1) ≤ (d i : ℤ)^2 := by
    have nonneg : 0 ≤ ((d i : ℤ) - q) * ((d i : ℤ) - q - 1) := by
      by_cases h : (d i : ℤ) ≤ q
      · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
      · exact mul_nonneg (by omega) (by omega)
    nlinarith
  have hs := sum_le_sum (s := S) fun i _ => one i
  rw [sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← Nat.cast_sum] at hs
  change (2 * (q : ℤ) + 1) * total - (S.card : ℤ) * (q * (q + 1)) ≤ _ at hs
  rw [← hdiv] at hs
  have goal : ((minimumSquares S.card total : ℕ) : ℤ) ≤ ((∑ i ∈ S, (d i)^2 : ℕ) : ℤ) := by
    push_cast
    change (S.card : ℤ) * q^2 + r * (2 * q + 1) ≤ ∑ i ∈ S, (d i : ℤ)^2
    convert hs using 1
    ring
  exact_mod_cast goal

theorem sum_squares_mod_two {ι : Type*} (S : Finset ι) (d : ι → ℕ) :
    (∑ i ∈ S, (d i)^2) % 2 = (∑ i ∈ S, d i) % 2 := by
  classical
  have square (v : ℕ) : v^2 % 2 = v % 2 := by
    rw [pow_two, Nat.mul_mod]
    rcases (show v % 2 = 0 ∨ v % 2 = 1 by omega) with h | h <;> rw [h]
  induction S using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [sum_insert hi]
    rw [Nat.add_mod (d i ^ 2), Nat.add_mod (d i), square, ih]

def profilePenalty (h K : ℕ) : ℕ :=
  min (min K (h * (13 - h) - K)) ((h / 2) * (13 - h))

abbrev profileAllowed (e D h K : ℕ) : Prop :=
  4 ≤ h ∧ h ≤ 9 ∧ K ≤ e ∧ K ≤ h * (13 - h) ∧
    4 * (e - K) ≤ (13 - h) ^ 2 ∧
    minimumSquares h K + minimumSquares (13 - h) (2 * e - K) ≤ D

/-- The profile inequality after multiplying by the denominator of the slope. -/
abbrev slopeInequality (e D p q h penalty : ℕ) : Prop :=
  12 * q * penalty + 13 * q * e + p * (117 - 2 * e) <
    q * (338 + D) + 12 * p * h

/-- Sum the profile bounds and use the degree capacity of the core. -/
theorem slope_sum {ι : Type*} (S : Finset ι) (size : S.card = 12)
    (e D p q : ℕ) (profileSize penalty : ι → ℕ)
    (capacity : ∑ i ∈ S, profileSize i ≤ 117 - 2 * e)
    (bounds : ∀ i ∈ S, slopeInequality e D p q (profileSize i) (penalty i)) :
    13 * e + ∑ i ∈ S, penalty i < 338 + D := by
  have hn : S.Nonempty := card_pos.mp (by omega)
  have hs := sum_lt_sum_of_nonempty hn (fun i hi => bounds i hi)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, size] at hs
  have hle := Nat.add_le_add_left (Nat.mul_le_mul_left (12*p) capacity) (q*(12*338+12*D))
  have hlt := hs.trans_le hle
  have factored : 12*q*(13*e + ∑ i ∈ S, penalty i) + 12*p*(117 - 2*e) <
      12*q*(338+D) + 12*p*(117 - 2*e) := by
    convert hlt using 1
    · rfl
    · ring
    · ring
  exact Nat.lt_of_mul_lt_mul_left (Nat.lt_of_add_lt_add_right factored)

def supportsSlope (e D p q : ℕ) : Prop :=
  ∀ h K, profileAllowed e D h K → slopeInequality e D p q h (profilePenalty h K)

def sharpCore (e D : ℕ) : Prop :=
  (e = 26 ∧ 208 ≤ D ∧ D ≤ 240) ∨
  (e = 27 ∧ 226 ≤ D ∧ D ≤ 250) ∨
  (e = 28 ∧ 246 ≤ D ∧ D ≤ 260)

private abbrev BandSound (e lo hi p q : ℕ) : Prop :=
  0 < q ∧ ∀ (h : Fin 10) (K : Fin 43), profileAllowed e hi h K →
    slopeInequality e lo p q h (profilePenalty h K)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

private theorem band_26 : BandSound 26 242 252 3 2 := by decide +kernel
private theorem band_27 : BandSound 27 252 264 3 2 := by decide +kernel
private theorem band_28_low : BandSound 28 244 244 0 1 := by decide +kernel
private theorem band_28 : BandSound 28 262 278 3 2 := by decide +kernel
private theorem band_29_low : BandSound 29 262 262 0 1 := by decide +kernel
private theorem band_29_mid : BandSound 29 264 266 2 3 := by decide +kernel
private theorem band_29_high : BandSound 29 268 270 1 1 := by decide +kernel
private theorem band_29 : BandSound 29 272 290 3 2 := by decide +kernel
private theorem band_30_low : BandSound 30 280 292 1 1 := by decide +kernel
private theorem band_30 : BandSound 30 294 304 3 2 := by decide +kernel
private theorem band_31 : BandSound 31 298 316 3 2 := by decide +kernel
private theorem band_32 : BandSound 32 316 330 3 2 := by decide +kernel
private theorem band_33 : BandSound 33 336 342 3 2 := by decide +kernel

private theorem byBand {e D lo hi p q : ℕ} (band : BandSound e lo hi p q)
    (he : e ≤ 42) (hlo : lo ≤ D) (hhi : D ≤ hi) :
    sharpCore e D ∨ ∃ p q : ℕ, 0 < q ∧ supportsSlope e D p q := by
  refine Or.inr ⟨p, q, band.1, ?_⟩
  intro h K hA
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := hA
  let h' : Fin 10 := ⟨h, by omega⟩
  let K' : Fin 43 := ⟨K, by omega⟩
  have hlt := band.2 h' K' ⟨h₁, h₂, h₃, h₄, h₅, h₆.trans hhi⟩
  exact hlt.trans_le (Nat.add_le_add_right
    (Nat.mul_le_mul_left q (Nat.add_le_add_left hlo 338)) _)

theorem profilePenalty_le (h K : ℕ) (h₁ : 4 ≤ h) (h₂ : h ≤ 9) :
    profilePenalty h K ≤ 21 := by
  exact (min_le_right _ _).trans (by interval_cases h <;> decide)

/-- A core passing every slope test falls in one of three small degree-square intervals. -/
theorem slope_or_sharp (e D : ℕ) (he : 26 ≤ e) (he' : e ≤ 42)
    (hD : minimumSquares 13 (2 * e) ≤ D) (even : D % 2 = 0) :
    sharpCore e D ∨ ∃ p q : ℕ, 0 < q ∧ supportsSlope e D p q := by
  by_cases large : 13 * e < 86 + D
  · refine Or.inr ⟨0, 1, by decide, ?_⟩
    intro h K ha
    have bound := profilePenalty_le h K ha.1 ha.2.1
    simp only [slopeInequality, mul_one, zero_mul, add_zero, one_mul]
    omega
  have upper : D ≤ 13 * e - 86 := by omega
  interval_cases e
  all_goals norm_num [minimumSquares] at hD
  · by_cases h : D ≤ 240
    · exact Or.inl (Or.inl ⟨rfl, hD, h⟩)
    · exact byBand band_26 (by decide) (by omega) (by omega)
  · by_cases h : D ≤ 250
    · exact Or.inl (Or.inr (Or.inl ⟨rfl, hD, h⟩))
    · exact byBand band_27 (by decide) (by omega) (by omega)
  · by_cases hlo : D ≤ 244
    · exact byBand band_28_low (by decide) hD hlo
    by_cases hhi : D ≤ 260
    · exact Or.inl (Or.inr (Or.inr ⟨rfl, by omega, hhi⟩))
    · exact byBand band_28 (by decide) (by omega) (by omega)
  · by_cases h₁ : D ≤ 262
    · exact byBand band_29_low (by decide) hD h₁
    by_cases h₂ : D ≤ 266
    · exact byBand band_29_mid (by decide) (by omega) h₂
    by_cases h₃ : D ≤ 270
    · exact byBand band_29_high (by decide) (by omega) h₃
    · exact byBand band_29 (by decide) (by omega) (by omega)
  · by_cases h : D ≤ 292
    · exact byBand band_30_low (by decide) hD h
    · exact byBand band_30 (by decide) (by omega) (by omega)
  · exact byBand band_31 (by decide) hD (by omega)
  · exact byBand band_32 (by decide) hD (by omega)
  · exact byBand band_33 (by decide) hD (by omega)
  all_goals omega

abbrev candidateProfile (e h K : ℕ) : Prop :=
  (e = 26 ∧ ((h = 4 ∧ 16 ≤ K ∧ K ≤ 20) ∨ (h = 6 ∧ 20 ≤ K ∧ K ≤ 23))) ∨
  (e = 27 ∧ ((h = 4 ∧ 16 ≤ K ∧ K ≤ 19) ∨ (h = 6 ∧ 20 ≤ K ∧ K ≤ 22))) ∨
  (e = 28 ∧ ((h = 4 ∧ 17 ≤ K ∧ K ≤ 19) ∨ (h = 6 ∧ 21 ≤ K ∧ K ≤ 22)))

private abbrev SharpBandSound (e lo hi : ℕ) : Prop :=
  ∀ (h : Fin 10) (K : Fin 43),
    profileAllowed e hi h K → ¬ candidateProfile e h K →
    slopeInequality e (max lo (minimumSquares h K + minimumSquares (13 - h.val)
      (2 * e - K.val))) 3 2 h (profilePenalty h K)

private theorem sharp_26 : SharpBandSound 26 208 240 := by decide +kernel
private theorem sharp_27 : SharpBandSound 27 226 250 := by decide +kernel
private theorem sharp_28 : SharpBandSound 28 246 260 := by decide +kernel

private theorem bySharpBand {e lo hi D h K : ℕ} (band : SharpBandSound e lo hi)
    (he : e ≤ 42) (hlo : lo ≤ D) (hhi : D ≤ hi) (ha : profileAllowed e D h K)
    (failed : ¬ slopeInequality e D 3 2 h (profilePenalty h K)) : candidateProfile e h K := by
  by_contra outside
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆⟩ := ha
  let h' : Fin 10 := ⟨h, by omega⟩
  let K' : Fin 43 := ⟨K, by omega⟩
  have hlt := band h' K' ⟨h₁, h₂, h₃, h₄, h₅, h₆.trans hhi⟩ outside
  exact failed (hlt.trans_le (Nat.add_le_add_right
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_left (max_le hlo h₆) 338)) _))

/-- A profile that obstructs the slope in the sharp core range has four or six vertices. -/
theorem sharp_profile_candidates {e D h K : ℕ} (sharp : sharpCore e D)
    (ha : profileAllowed e D h K)
    (failed : ¬ slopeInequality e D 3 2 h (profilePenalty h K)) : candidateProfile e h K := by
  rcases sharp with ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩ | ⟨rfl, hlo, hhi⟩
  · exact bySharpBand sharp_26 (by decide) hlo hhi ha failed
  · exact bySharpBand sharp_27 (by decide) hlo hhi ha failed
  · exact bySharpBand sharp_28 (by decide) hlo hhi ha failed

end N5Reduction.IndependentCoreSlope
