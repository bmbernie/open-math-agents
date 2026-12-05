import IndependentCoreSlope

/-! Degree-square and penalty bounds for partially assigned core profiles. -/

namespace N5Reduction.IndependentCoreSlope

open Finset

def intervalSquareCorrection (q lower upper : ℕ) : ℕ :=
  let a := lower - (q + 1)
  let b := q - upper
  a * (a + 1) + b * (b + 1)

theorem intervalSquareCorrection_le (q lower value upper : ℕ)
    (hl : lower ≤ value) (hu : value ≤ upper) :
    (intervalSquareCorrection q lower upper : ℤ) ≤
      ((value : ℤ) - q) * ((value : ℤ) - q - 1) := by
  by_cases hv : value ≤ q
  · have ha : lower - (q + 1) = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hb : ((q - upper : ℕ) : ℤ) ≤ (q : ℤ) - value := by
      rw [← Nat.cast_sub hv]
      exact_mod_cast Nat.sub_le_sub_left hu q
    simp only [intervalSquareCorrection, ha, zero_mul, zero_add,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((q : ℤ) - value) * ((q : ℤ) - value + 1) := by
        exact mul_le_mul hb (by omega) (by omega) (by omega)
      _ = _ := by ring
  · have hb : q - upper = 0 := Nat.sub_eq_zero_of_le (by omega)
    have hq : q + 1 ≤ value := by omega
    have ha : ((lower - (q + 1) : ℕ) : ℤ) ≤ (value : ℤ) - q - 1 := by
      have cast_eq : ((value - (q + 1) : ℕ) : ℤ) = (value : ℤ) - q - 1 := by
        rw [Nat.cast_sub hq, Nat.cast_add, Nat.cast_one, sub_add_eq_sub_sub]
      rw [← cast_eq]
      exact_mod_cast Nat.sub_le_sub_right hl (q + 1)
    simp only [intervalSquareCorrection, hb, zero_mul, add_zero,
      Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    calc
      _ ≤ ((value : ℤ) - q - 1) * ((value : ℤ) - q - 1 + 1) := by
        exact mul_le_mul ha (by omega) (by omega) (by omega)
      _ = _ := by ring

theorem minimumSquares_box_le {ι : Type*} (S : Finset ι) (d lower upper : ι → ℕ)
    (hl : ∀ i ∈ S, lower i ≤ d i) (hu : ∀ i ∈ S, d i ≤ upper i) :
    let total := ∑ i ∈ S, d i
    minimumSquares S.card total +
      (∑ i ∈ S, intervalSquareCorrection (total / S.card) (lower i) (upper i)) ≤
      ∑ i ∈ S, (d i)^2 := by
  let total := ∑ i ∈ S, d i
  let q := total / S.card
  let r := total % S.card
  let extra (i : ι) := intervalSquareCorrection q (lower i) (upper i)
  have hdiv : (S.card : ℤ) * q + r = total := by
    exact_mod_cast Nat.div_add_mod total S.card
  have point (i : ι) (hi : i ∈ S) :
      (extra i : ℤ) + (2 * (q : ℤ) + 1) * (d i : ℤ) - q * (q + 1) ≤ (d i : ℤ)^2 := by
    have h := intervalSquareCorrection_le q (lower i) (d i) (upper i) (hl i hi) (hu i hi)
    change (extra i : ℤ) ≤ _ at h
    nlinarith
  have hs := sum_le_sum (s := S) point
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul,
    ← Nat.cast_sum, ← Nat.cast_sum] at hs
  change (↑(∑ i ∈ S, extra i) : ℤ) + (2 * (q : ℤ) + 1) * total -
    S.card * (q * (q + 1)) ≤ _ at hs
  rw [← hdiv] at hs
  have goal : ((minimumSquares S.card total + ∑ i ∈ S, extra i : ℕ) : ℤ) ≤
      ((∑ i ∈ S, (d i)^2 : ℕ) : ℤ) := by
    push_cast
    change (S.card : ℤ) * q^2 + r * (2 * q + 1) + ∑ i ∈ S, (extra i : ℤ) ≤
      ∑ i ∈ S, (d i : ℤ)^2
    rw [← Nat.cast_sum]
    convert hs using 1
    ring
  exact_mod_cast goal

theorem profile_penalty_add_le {h degree available : ℕ} (hh : h % 2 = 0)
    (hd : degree ≤ h) (ha : degree ≤ available) :
    min degree (h - degree) + degree ≤ 2 * min available (h / 2) := by
  by_cases low : degree ≤ h / 2
  · have left : degree ≤ h - degree := by omega
    rw [min_eq_left left]
    simpa only [two_mul] using Nat.mul_le_mul_left 2 (le_min ha low)
  · have right : h - degree ≤ degree := by omega
    have ample : h / 2 ≤ available := by omega
    rw [min_eq_right right, min_eq_right ample]
    omega

/-- Bound the unassigned penalty using the remaining number of cross incidences. -/
theorem remainingPenalty_le {ι : Type*} (S : Finset ι) (h : ℕ) (hh : h % 2 = 0)
    (degree available : ι → ℕ)
    (hd : ∀ i ∈ S, degree i ≤ h) (ha : ∀ i ∈ S, degree i ≤ available i) :
    (∑ i ∈ S, min (degree i) (h - degree i)) ≤
      min (∑ i ∈ S, degree i)
        (2 * ∑ i ∈ S, min (available i) (h / 2) - ∑ i ∈ S, degree i) := by
  apply le_min
  · exact sum_le_sum (fun i _ => min_le_left _ _)
  · have hbound := sum_le_sum (s := S) fun i hi => profile_penalty_add_le hh (hd i hi) (ha i hi)
    rw [sum_add_distrib, ← mul_sum] at hbound
    omega

end N5Reduction.IndependentCoreSlope
