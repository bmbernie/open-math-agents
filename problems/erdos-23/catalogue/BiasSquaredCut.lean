import FiniteFlagRows
import FiniteTemplateCuts
import Mathlib.Tactic.Linarith

/-! Optimize the colors of an independent set using the squared neighbor bias. -/

namespace Erdos23Catalogue

open Finset N5Reduction
open scoped Classical

def cutSign : Option Bool → ℤ
  | none => 0
  | some false => -1
  | some true => 1

noncomputable def neighborBias (G : SimpleGraph V) (fixed : V → Option Bool) (v : V) : ℤ :=
  ∑ y, cutSign (fixed y) * (w G v y : ℤ)

/-- Optimize each vertex of an independent free set, recording its exact gain
over independent coins. Losses count ordered edges. -/
theorem exists_independent_free_cut (G : SimpleGraph V) (fixed : V → Option Bool)
    (independent : ∀ i j, fixed i = none → fixed j = none → ¬ G.Adj i j) :
    ∃ c : Col, (∑ i, ∑ j, Erdos23Finite.doubledExpectedWeight fixed (fun i j => w G i j) i j) =
      2 * (loss G c univ : ℤ) + 2 * (∑ i, if fixed i = none then |neighborBias G fixed i| else 0) := by
  let a (i j : V) : ℤ := w G i j
  let b := neighborBias G fixed
  let best (i : V) : Bool := (fixed i).getD (decide (b i < 0))
  let c (i : V) : Fin 2 := if best i then 1 else 0
  let E := Erdos23Finite.doubledExpectedWeight fixed a
  let D (i j : V) : ℤ :=
    if fixed i = none then (if best i then -1 else 1) * (cutSign (fixed j) * a i j) else 0
  have hsym (i j : V) : a i j = a j i := by simp [a, w, G.adj_comm]
  have point (i j : V) : E i j = 2 * (mono G c i j : ℤ) + D i j + D j i := by
    cases hi : fixed i with
    | none =>
      cases hj : fixed j with
      | none =>
        have e := independent i j hi hj
        simp [E, Erdos23Finite.doubledExpectedWeight, hi, hj, a, mono, w, e, D, cutSign]
      | some y =>
        have hb : best j = y := by simp [best, hj]
        cases hci : best i <;> cases y <;>
          simp [E, Erdos23Finite.doubledExpectedWeight, hi, hj, c, hci, hb, D, cutSign, a, mono] <;>
          ring
    | some x =>
      cases hj : fixed j with
      | none =>
        have swap : (w G i j : ℤ) = w G j i := hsym i j
        have hb : best i = x := by simp [best, hi]
        cases hcj : best j <;> cases x <;>
          simp [E, Erdos23Finite.doubledExpectedWeight, hi, hj, c, hcj, hb, D, cutSign,
            a, mono, swap] <;> ring
      | some y =>
        cases x <;> cases y <;>
          simp [E, Erdos23Finite.doubledExpectedWeight, hi, hj, c, best, a, mono, D]
  have row (i : V) : (∑ j, D i j) = if fixed i = none then |b i| else 0 := by
    by_cases hi : fixed i = none
    · simp only [D, hi, if_true, ← mul_sum]
      change (if best i then -1 else 1) * b i = |b i|
      by_cases neg : b i < 0
      · simp [best, hi, neg, abs_of_neg neg]
      · simp [best, hi, neg, abs_of_nonneg (le_of_not_gt neg)]
    · simp [D, hi]
  have sumPoint := sum_congr (s₁ := (univ : Finset V)) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun j _ => point i j
  simp only [sum_add_distrib, ← mul_sum] at sumPoint
  rw [sum_comm (f := fun i j => D j i)] at sumPoint
  refine ⟨c, ?_⟩
  change (∑ i, ∑ j, E i j) = 2 * (loss G c univ : ℤ) +
    2 * ∑ i, if fixed i = none then |b i| else 0
  simpa only [row, loss, total, Nat.cast_sum, two_mul, add_assoc] using sumPoint

/-- Use any vertexwise lower estimate on scaled absolute bias. -/
theorem expected_cut_credit_lower (G : SimpleGraph V) (threshold scale : ℕ)
    (lower : ∀ c : Col, threshold ≤ loss G c univ) (fixed : V → Option Bool)
    (independent : ∀ i j, fixed i = none → fixed j = none → ¬ G.Adj i j)
    (credit : V → ℤ) (credit_le : ∀ i, fixed i = none → credit i ≤ scale * |neighborBias G fixed i|) :
    2 * (scale : ℤ) * (threshold : ℤ) + 2 * (∑ x, if fixed x = none then credit x else 0) ≤
      scale * ∑ i, ∑ j, Erdos23Finite.doubledExpectedWeight fixed (fun i j => w G i j) i j := by
  obtain ⟨c, equality⟩ := exists_independent_free_cut G fixed independent
  have cut : (threshold : ℤ) ≤ loss G c univ := by exact_mod_cast lower c
  have scaledCut := mul_le_mul_of_nonneg_left cut (Int.natCast_nonneg scale)
  have strength (i : V) : (if fixed i = none then credit i else 0) ≤
      scale * (if fixed i = none then |neighborBias G fixed i| else 0) := by
    by_cases hi : fixed i = none
    · simpa [hi] using credit_le i hi
    · simp [hi]
  have sumStrength := sum_le_sum (s := (univ : Finset V)) fun i _ => strength i
  rw [← mul_sum] at sumStrength
  rw [equality, mul_add]
  nlinarith

theorem abs_neighborBias_le_degree (G : SimpleGraph V) (fixed : V → Option Bool) (i : V) :
    |neighborBias G fixed i| ≤ G.degree i := by
  let a (y : V) : ℤ := w G i y
  have deg : (∑ y, a y) = G.degree i := by
    rw [← degreeOn_univ G i, degreeOn, Nat.cast_sum]
  have bound (y : V) : -a y ≤ cutSign (fixed y) * a y ∧ cutSign (fixed y) * a y ≤ a y := by
    have zero : 0 ≤ a y := Int.natCast_nonneg _
    cases h : fixed y with
    | none => simp [cutSign, zero]
    | some t => cases t <;> simp [cutSign, zero]
  have blo := sum_le_sum (s := (univ : Finset V)) fun y _ => (bound y).1
  have bhi := sum_le_sum (s := (univ : Finset V)) fun y _ => (bound y).2
  rw [sum_neg_distrib, deg] at blo
  rw [deg] at bhi
  exact abs_le.mpr ⟨blo, bhi⟩

/-- The squared bias gives a valid credit under maximum degree nine. -/
theorem expected_cut_biasSquared_lower (G : SimpleGraph V) (cap : ∀ v, G.degree v ≤ 9)
    (threshold : ℕ) (lower : ∀ c : Col, threshold ≤ loss G c univ)
    (fixed : V → Option Bool)
    (independent : ∀ i j, fixed i = none → fixed j = none → ¬ G.Adj i j) :
    18 * (threshold : ℤ) + 2 * (∑ x, if fixed x = none then (neighborBias G fixed x)^2 else 0) ≤
      9 * ∑ i, ∑ j, Erdos23Finite.doubledExpectedWeight fixed (fun i j => w G i j) i j := by
  refine expected_cut_credit_lower G threshold 9 lower fixed independent _ (fun i _ => ?_)
  have hb : |neighborBias G fixed i| ≤ 9 :=
    (abs_neighborBias_le_degree G fixed i).trans (by exact_mod_cast cap i)
  have h := mul_le_mul_of_nonneg_left hb (abs_nonneg (neighborBias G fixed i))
  rw [← sq_abs, pow_two]
  simpa [mul_comm] using h

/-- Bias contributed by unknown outside neighbors admits a different quadratic
lower estimate when its magnitude has a smaller known bound. -/
theorem product_le_abs_of_abs_le (bias outside bound : ℤ) (h : |outside| ≤ bound) :
    bias * outside ≤ bound * |bias| := by
  calc
    _ ≤ |bias * outside| := le_abs_self _
    _ = |bias| * |outside| := abs_mul _ _
    _ ≤ |bias| * bound := mul_le_mul_of_nonneg_left h (abs_nonneg _)
    _ = _ := mul_comm _ _

end Erdos23Catalogue
