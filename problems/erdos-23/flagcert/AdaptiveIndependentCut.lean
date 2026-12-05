import CertifiedGraphRows
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.LinearCombination

/-! Improve a partial cut by choosing the colors of independent vertices individually. -/
namespace Erdos23Enumeration

open Finset

variable {n lo hi : ℕ}

private def signedLoss (A : AdjMatrix n) (s : Fin n → ℤ) : ℤ :=
  ∑ x, ∑ y, adjWeight A 1 x y * (1 + s x * s y)

private def neighborCharge (A : AdjMatrix n) (s : Fin n → ℤ) (x : Fin n) : ℤ :=
  ∑ y, adjWeight A 1 x y * s y

private theorem neighborCharge_abs_le (A : AdjMatrix n) (s : Fin n → ℤ)
    (values : ∀ x, s x = -1 ∨ s x = 0 ∨ s x = 1) (x : Fin n) :
    |neighborCharge A s x| ≤ (degree A x : ℤ) := by
  unfold neighborCharge degree
  rw [Nat.cast_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro y _
  rcases values y with h | h | h <;> cases hadj : A x y <;> simp [h, adjWeight, hadj]

private theorem signedLoss_add (A : AdjMatrix n) (symm : Symmetric A)
    (s t : Fin n → ℤ) (separate : ∀ x y, adjWeight A 1 x y * (t x * t y) = 0) :
    signedLoss A (s + t) = signedLoss A s + 2 * ∑ x, t x * neighborCharge A s x := by
  have expand (x y : Fin n) :
      adjWeight A 1 x y * (1 + (s + t) x * (s + t) y) =
        adjWeight A 1 x y * (1 + s x * s y) +
          (adjWeight A 1 x y * (t x * s y) + adjWeight A 1 x y * (s x * t y)) := by
    simp only [Pi.add_apply]
    linear_combination separate x y
  have commute : (∑ x, ∑ y, adjWeight A 1 x y * (s x * t y)) =
      ∑ x, ∑ y, adjWeight A 1 x y * (t x * s y) := by
    rw [sum_comm]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    simp only [adjWeight, symm y x, mul_comm (s y) (t x)]
  have basic : (∑ x, ∑ y, adjWeight A 1 x y * (t x * s y)) =
      ∑ x, t x * neighborCharge A s x := by
    refine sum_congr rfl fun x _ => ?_
    rw [neighborCharge, mul_sum]
    exact sum_congr rfl fun y _ => by ring
  simp_rw [signedLoss, expand, sum_add_distrib, commute, basic]
  ring

/-- The sum of squared signed neighbor counts gives a gain over coloring the independent set at random. -/
theorem CutObstruction.adaptive_independent_lower {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A) (s : Fin n → ℤ) (cap : ℕ)
    (values : ∀ x, s x = -1 ∨ s x = 0 ∨ s x = 1)
    (independent : ∀ x y, s x = 0 → s y = 0 → A x y = false)
    (degreeBound : ∀ x, s x = 0 → degree A x ≤ cap) :
    2 * (∑ x ∈ univ.filter (fun x => s x = 0), neighborCharge A s x ^ 2) ≤
      (cap : ℤ) * (signedLoss A s - 104) := by
  let t (x : Fin n) : ℤ :=
    if s x = 0 then if 0 ≤ neighborCharge A s x then -1 else 1 else 0
  have filled (x : Fin n) : (s + t) x = -1 ∨ (s + t) x = 1 := by
    rcases values x with hx | hx | hx <;> simp [t, hx]
    omega
  have separate (x y : Fin n) : adjWeight A 1 x y * (t x * t y) = 0 := by
    by_cases hx : s x = 0 <;> by_cases hy : s y = 0 <;> simp [t, hx, hy]
    simp [adjWeight, independent x y hx hy]
  have gain (x : Fin n) : t x * neighborCharge A s x =
      -(if s x = 0 then |neighborCharge A s x| else 0) := by
    by_cases hx : s x = 0
    · by_cases hc : 0 ≤ neighborCharge A s x
      · simp [t, hx, hc, abs_of_nonneg hc]
      · simp [t, hx, hc, abs_of_neg (lt_of_not_ge hc)]
    · simp [t, hx]
  have estimate := signedLoss_add A bad.symmetric s t separate
  have finished : 104 ≤ signedLoss A (s + t) := by
    let c (x : Fin n) := decide ((s + t) x = 1)
    have objective := bad.cutLower c
    have same (x y : Fin n) : adjWeight A 1 x y * (1 + (s + t) x * (s + t) y) =
        2 * (if c x = c y then adjWeight A 1 x y else 0) := by
      rcases filled x with hx | hx <;> rcases filled y with hy | hy <;>
        simp only [c, hx, hy] <;> norm_num [mul_comm]
    simp_rw [signedLoss, same, ← mul_sum]
    linarith
  have squares : (∑ x ∈ univ.filter (fun x => s x = 0), neighborCharge A s x ^ 2) ≤
      (cap : ℤ) * ∑ x ∈ univ.filter (fun x => s x = 0), |neighborCharge A s x| := by
    rw [mul_sum]
    refine sum_le_sum fun x hx => ?_
    have degreeCap : (degree A x : ℤ) ≤ cap := by exact_mod_cast degreeBound x (mem_filter.mp hx).2
    rw [pow_two, ← abs_mul_abs_self]
    exact mul_le_mul_of_nonneg_right ((neighborCharge_abs_le A s values x).trans degreeCap)
      (abs_nonneg _)
  simp_rw [gain, sum_neg_distrib, ← sum_filter] at estimate
  have credit : 2 * (∑ x ∈ univ.filter (fun x => s x = 0), |neighborCharge A s x|) ≤
      signedLoss A s - 104 := by linarith
  nlinarith [mul_le_mul_of_nonneg_left credit (Int.natCast_nonneg cap)]

end Erdos23Enumeration
