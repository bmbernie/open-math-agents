import IndependentCoreSlope

/-! A weighted incidence bound for sharp cores with twenty-eight edges. -/

namespace N5Reduction.IndependentCoreSlope

open Finset

def coreDegreeCap28 (D : ℕ) : ℕ := if D ≤ 248 then 6 else if D ≤ 254 then 7 else 8

theorem le_coreDegreeCap28 {D d : ℕ} (hD : D ≤ 260) (hd : d ≤ 9)
    (sq : d ^ 2 + minimumSquares 12 (56-d) ≤ D) : d ≤ coreDegreeCap28 D := by
  by_cases low : D ≤ 248 <;> by_cases mid : D ≤ 254
  all_goals simp only [coreDegreeCap28, low, mid, if_true, if_false]
  all_goals interval_cases d <;> norm_num [minimumSquares] at sq <;> omega

private theorem weighted_246 : ∀ (h : Fin 10) (K : Fin 29), profileAllowed 28 246 h K →
    7 * profilePenalty h K + 5 * K.val ≤ 152 + 16 * h.val := by decide +kernel

private theorem weighted_260 : ∀ (h : Fin 10) (K : Fin 29), profileAllowed 28 260 h K →
    9 * profilePenalty h K + 7 * K.val ≤ 192 + 24 * h.val := by decide +kernel

private theorem per_profile_246 {h K L : ℕ} (allow : profileAllowed 28 246 h K)
    (better : L ≤ profilePenalty h K) : 7*L + 5*K ≤ 152 + 16*h := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := allow
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 7 better) _).trans
    (weighted_246 ⟨h, by omega⟩ ⟨K, by omega⟩ ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩)

private theorem per_profile_260 {D h K L : ℕ} (Dle : D ≤ 260) (allow : profileAllowed 28 D h K)
    (better : L ≤ profilePenalty h K) : 9*L + 7*K ≤ 192 + 24*h := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆⟩ := allow
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 9 better) _).trans
    (weighted_260 ⟨h, by omega⟩ ⟨K, by omega⟩ ⟨h₁,h₂,h₃,h₄,h₅,h₆.trans Dle⟩)

/-- The weighted incidence budget rules out a twenty-eight-edge sharp core. -/
theorem e28_contradiction {ι : Type*} (S : Finset ι) (size : S.card = 12) {m D : ℕ}
    (edgeLo : 88 ≤ m) (edgeHi : m ≤ 89) (squareLo : 246 ≤ D) (squareHi : D ≤ 260)
    (even : D % 2 = 0) (profileSize incidence penalty : ι → ℕ)
    (degreeSum : (∑ a ∈ S, profileSize a) = m - 28)
    (weighted : 504 - D - coreDegreeCap28 D * (89 - m) ≤ ∑ a ∈ S, incidence a)
    (cutLower : 338 + D ≤ 13 * 28 + ∑ a ∈ S, penalty a)
    (allowed : ∀ a ∈ S, profileAllowed 28 D (profileSize a) (incidence a))
    (penaltyBound : ∀ a ∈ S, penalty a ≤ profilePenalty (profileSize a) (incidence a)) : False := by
  by_cases low : D = 246
  · subst D
    have summed := sum_le_sum (s := S) fun a ha =>
      per_profile_246 (allowed a ha) (penaltyBound a ha)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, size, degreeSum] at summed
    norm_num [coreDegreeCap28] at weighted summed cutLower
    omega
  · have summed := sum_le_sum (s := S) fun a ha =>
      per_profile_260 squareHi (allowed a ha) (penaltyBound a ha)
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, size, degreeSum] at summed
    interval_cases m <;> interval_cases D <;>
      norm_num [coreDegreeCap28] at weighted summed cutLower even <;> omega

/-- Degree five and the tight square sum also rule out the 87-edge case. -/
theorem e28_contradiction_of_tight_degrees {ι : Type*} (S : Finset ι) (size : S.card = 12)
    {m : ℕ} (edgeLo : 87 ≤ m) (edgeHi : m ≤ 89) (profileSize incidence penalty : ι → ℕ)
    (degreeSum : (∑ a ∈ S, profileSize a) = m - 28)
    (weighted : 258 - 5*(89 - m) ≤ ∑ a ∈ S, incidence a)
    (cutLower : 338 + 246 ≤ 13*28 + ∑ a ∈ S, penalty a)
    (allowed : ∀ a ∈ S, profileAllowed 28 246 (profileSize a) (incidence a))
    (penaltyBound : ∀ a ∈ S, penalty a ≤ profilePenalty (profileSize a) (incidence a)) :
    False := by
  have summed := sum_le_sum (s := S) fun a ha =>
    per_profile_246 (allowed a ha) (penaltyBound a ha)
  simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, size, degreeSum] at summed
  interval_cases m <;> norm_num at weighted cutLower summed <;> omega

end N5Reduction.IndependentCoreSlope
