import CertifiedGraphRows

/-! The cut obtained by adding one nonneighbor to a vertex neighborhood.
This is the rooted flip used in the Left to Solve reduction
`Erdos23.erdos_23.variants.n5.R2.H1.R1.H2.R2`. -/

namespace Erdos23Catalogue

open Erdos23Enumeration Erdos23Finite Finset

private theorem adjWeight_degree {n : ℕ} (A : AdjMatrix n) (u : Fin n) :
    (∑ y, adjWeight A 1 u y) = (degree A u : ℤ) := by
  unfold degree
  rw [Nat.cast_sum]
  exact sum_congr rfl fun y _ => by cases hy : A u y <;> simp [adjWeight, hy]

theorem rooted_flip_of_obstruction {n lo hi : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A) (u x : Fin n) (hx : A u x = false) :
    2 * (∑ y, if A u y then (degree A y : ℤ) else 0) + 2 * degree A x + 52 ≤
      (orderedEdges A : ℤ) + 4 * (∑ y, if A u y && A x y then (1 : ℤ) else 0) := by
  let a := adjWeight A 1
  let color (i : Fin n) := A u i || decide (i = x)
  let main (i j : Fin n) := if A u i then a i j else 0
  let one (i j : Fin n) := if i = x then a i j else 0
  let cross (i j : Fin n) := if i = x ∧ A u j = true then a i j else 0
  have sym (i j : Fin n) : a i j = a j i := by simp only [a, adjWeight, bad.symmetric i j]
  have point (i j : Fin n) : (if color i = color j then a i j else 0) +
      (main i j + main j i) + (one i j + one j i) = a i j + 2 * (cross i j + cross j i) := by
    by_cases hi : i = x
    · subst i
      by_cases hj : j = x
      · subst j
        simp [a, adjWeight, bad.loopless x, color, main, one, cross]
      · cases hj' : A u j <;> simp [color, main, one, cross, hx, hj, hj', sym x j, two_mul, add_assoc]
    · by_cases hj : j = x
      · subst j
        cases hi' : A u i <;> simp [color, main, one, cross, hx, hi, hi', sym x i, two_mul, add_assoc]
      · cases hi' : A u i <;> cases hj' : A u j <;>
          simp [color, main, one, cross, hi, hj, hi', hj', sym i j]
        have hf := bad.triangleFree i u j ((bad.symmetric i u).trans hi') hj'
        simp [a, adjWeight, hf, bad.symmetric j i]
  have total := sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset (Fin n))) rfl fun j _ => point i j
  have flipSum (f : Fin n → Fin n → ℤ) : (∑ i, ∑ j, f j i) = ∑ i, ∑ j, f i j := sum_comm
  have mainSum : (∑ i, ∑ j, main i j) = ∑ i, if A u i then (degree A i : ℤ) else 0 := by
    apply sum_congr rfl
    intro i _
    cases hi : A u i <;> simp [main, hi, a, adjWeight_degree]
  have oneSum : (∑ i, ∑ j, one i j) = (degree A x : ℤ) := by
    simp only [one, ← ite_sum_zero, sum_ite_eq', mem_univ, if_true, a, adjWeight_degree]
  have crossSum : (∑ i, ∑ j, cross i j) = ∑ j, if A u j && A x j then (1 : ℤ) else 0 := by
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases h : A u j <;> cases hj : A x j <;>
      simp [cross, h, hj, a, adjWeight]
  have edgeSum : (∑ i, ∑ j, a i j) = (orderedEdges A : ℤ) := by
    simp [a, adjWeight_degree, orderedEdges, Nat.cast_sum]
  simp only [sum_add_distrib, ← mul_sum] at total
  rw [flipSum main, flipSum one, flipSum cross, mainSum, oneSum, crossSum, edgeSum] at total
  have lower := bad.cutLower color
  change 52 ≤ ∑ i, ∑ j, if color i = color j then a i j else 0 at lower
  linarith

end Erdos23Catalogue
