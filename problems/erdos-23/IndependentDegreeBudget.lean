import CertifiedGraphRows

/-! Degree capacity on the complement of an independent set. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

private theorem CutObstruction.independent_degree_sums {n lo hi : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A)
    (S : Finset (Fin n)) (independent : ∀ i ∈ S, ∀ j ∈ S, A i j = false) :
    orderedEdges A + 52 ≤ 2 * (∑ i ∈ Sᶜ, degree A i) ∧
      2 * (∑ i ∈ S, degree A i) + 52 ≤ orderedEdges A := by
  classical
  let weight (i j : Fin n) : ℕ := if A i j then 1 else 0
  let count (X Y : Finset (Fin n)) := ∑ i ∈ X, ∑ j ∈ Y, weight i j
  have split (f : Fin n → ℕ) : (∑ i, f i) = (∑ i ∈ S, f i) + ∑ i ∈ Sᶜ, f i :=
    (sum_add_sum_compl S f).symm
  have empty : count S S = 0 := by
    unfold count
    exact sum_eq_zero fun i hi => sum_eq_zero fun j hj => by simp [weight, independent i hi j hj]
  have symm : count S Sᶜ = count Sᶜ S := by
    unfold count
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    exact sum_congr rfl fun i _ => by simp only [weight, bad.symmetric i j]
  have deg (i : Fin n) : (∑ j, weight i j) = degree A i := rfl
  have atCompl : (∑ i ∈ Sᶜ, degree A i) = count Sᶜ S + count Sᶜ Sᶜ := by
    simp_rw [← deg, split (weight _), sum_add_distrib, count]
  have atSet : (∑ i ∈ S, degree A i) = count S S + count S Sᶜ := by
    simp_rw [← deg, split (weight _), sum_add_distrib, count]
  have eq : orderedEdges A + count Sᶜ Sᶜ = 2 * (∑ i ∈ Sᶜ, degree A i) := by
    rw [orderedEdges, split (degree A), atSet, atCompl, empty, symm]
    omega
  have lower : 52 ≤ count Sᶜ Sᶜ := by
    have h := bad.cutLower (fun i => decide (i ∈ S))
    have main : (∑ i, ∑ j, if decide (i ∈ S) = decide (j ∈ S)
        then adjWeight A 1 i j else 0) = (count S S : ℤ) + count Sᶜ Sᶜ := by
      rw [← sum_add_sum_compl S]
      simp only [count, Nat.cast_sum]
      congr 1
      · apply sum_congr rfl
        intro i hi
        simp only [hi, decide_true, ← sum_filter]
        have hf : univ.filter (fun j : Fin n => true = decide (j ∈ S)) = S := by
          ext j
          by_cases hj : j ∈ S <;> simp [hj]
        rw [hf]
        exact sum_congr rfl fun j _ => by simp [adjWeight, weight]
      · apply sum_congr rfl
        intro i hi
        have hn := mem_compl.mp hi
        simp only [hn, decide_false, ← sum_filter]
        have hf : univ.filter (fun j : Fin n => false = decide (j ∈ S)) = Sᶜ := by
          ext j
          by_cases hj : j ∈ S <;> simp [hj]
        rw [hf]
        exact sum_congr rfl fun j _ => by simp [adjWeight, weight]
    rw [main, empty, Nat.cast_zero, zero_add] at h
    exact_mod_cast h
  have outside := (Nat.add_le_add_left lower (orderedEdges A)).trans eq.le
  have total : orderedEdges A = (∑ i ∈ S, degree A i) + ∑ i ∈ Sᶜ, degree A i :=
    split (degree A)
  exact ⟨outside, by omega⟩

/-- An independent set gives a cut whose monochromatic edges all lie in its complement. -/
theorem CutObstruction.independent_degree_budget {n lo hi d : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A) (cap : ∀ i, degree A i ≤ d)
    (S : Finset (Fin n)) (independent : ∀ i ∈ S, ∀ j ∈ S, A i j = false) :
    orderedEdges A + 52 ≤ 2 * ((n - S.card) * d) := by
  have upper : (∑ i ∈ Sᶜ, degree A i) ≤ (n - S.card) * d := by
    simpa [card_compl] using sum_le_sum (s := Sᶜ) (fun i _ => cap i)
  exact (bad.independent_degree_sums S independent).1.trans (Nat.mul_le_mul_left 2 upper)

/-- The minimum degree uses up at least that many crossing edges per independent vertex. -/
theorem CutObstruction.independent_minimum_degree_budget {n lo hi d : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A) (S : Finset (Fin n))
    (independent : ∀ i ∈ S, ∀ j ∈ S, A i j = false) (minimum : ∀ i ∈ S, d ≤ degree A i) :
    2 * (S.card * d) + 52 ≤ orderedEdges A := by
  have left : S.card * d ≤ ∑ i ∈ S, degree A i := by simpa using sum_le_sum minimum
  exact (Nat.add_le_add_right (Nat.mul_le_mul_left 2 left) 52).trans
    (bad.independent_degree_sums S independent).2

theorem CutObstruction.independent_card_le_of_degree_budget {n lo hi cap bound : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A) (degreeBound : ∀ i, degree A i ≤ cap)
    (tooMany : 2 * ((n - (bound + 1)) * cap) < orderedEdges A + 52)
    (S : Finset (Fin n)) (independent : ∀ i ∈ S, ∀ j ∈ S, A i j = false) : S.card ≤ bound := by
  by_contra! h
  have compare : n - S.card ≤ n - (bound + 1) := Nat.sub_le_sub_left h n
  exact (not_lt_of_ge ((bad.independent_degree_budget degreeBound S independent).trans
    (Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right cap compare)))) tooMany

end Erdos23Enumeration
