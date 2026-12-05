import CertifiedGraphRows

/-! Count pentagons through a pivot via the common neighbors of an opposite edge. -/

namespace Erdos23Catalogue

open Erdos23Enumeration Erdos23Finite Finset

theorem rooted_pentagon_mass {n lo hi : ℕ} {A : AdjMatrix n}
    (bad : CutObstruction n lo hi A)
    (sat : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true)
    (v : Fin n) :
    let exterior := univ.filter fun x => A v x = false
    let common (x : Fin n) := (univ.filter fun z => (A v z && A x z) = true).card
    let pairs := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then (1 : ℕ) else 0
    let pentagons := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then common x * common y else 0
    let witnesses := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then common x + common y else 0
    52 ≤ pentagons ∧ witnesses ≤ pentagons + pairs := by
  dsimp only
  let exterior := univ.filter fun x => A v x = false
  let common (x : Fin n) := (univ.filter fun z => (A v z && A x z) = true).card
  let pairs := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then (1 : ℕ) else 0
  let pentagons := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then common x * common y else 0
  let witnesses := ∑ x ∈ exterior, ∑ y ∈ exterior, if A x y then common x + common y else 0
  change 52 ≤ pentagons ∧ witnesses ≤ pentagons + pairs
  have witness (x : Fin n) (hx : x ∈ exterior) (h : v ≠ x) : 1 ≤ common x := by
    obtain ⟨z, hv, hx'⟩ := sat v x h (mem_filter.mp hx).2
    apply card_pos.mpr
    exact ⟨z, mem_filter.mpr ⟨mem_univ _, by simp [hv, hx']⟩⟩
  have lower (x : Fin n) (hx : x ∈ exterior) (y : Fin n) (hy : y ∈ exterior) (h : A x y = true) :
      1 ≤ common x ∧ 1 ≤ common y := by
    have hav := (mem_filter.mp hx).2
    have hbv := (mem_filter.mp hy).2
    exact ⟨witness x hx (fun eq => Bool.false_ne_true (hbv.symm.trans (eq ▸ h))),
      witness y hy (fun eq => Bool.false_ne_true (hav.symm.trans ((bad.symmetric v x).trans (eq ▸ h))))⟩
  have cut := bad.cutLower (A v)
  have cut_eq : (∑ x, ∑ y, if A v x = A v y then adjWeight A 1 x y else 0) = (pairs : ℤ) := by
    simp only [pairs, Nat.cast_sum, exterior, sum_filter, Nat.cast_ite, Nat.cast_zero, Nat.cast_one]
    apply sum_congr rfl
    intro x _
    cases hx : A v x
    · simp only [if_true]
      apply sum_congr rfl
      intro y _
      cases A v y <;> cases hxy : A x y <;> simp [hxy, adjWeight]
    · simp only [Bool.true_eq_false, if_false]
      apply sum_eq_zero
      intro y _
      cases hy : A v y
      · simp
      · have hxy := bad.triangleFree x v y ((bad.symmetric x v).trans hx) hy
        simp [hxy, adjWeight]
  rw [cut_eq] at cut
  refine ⟨(by exact_mod_cast cut : 52 ≤ pairs).trans ?_, ?_⟩
  · apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases h : A x y = true
    · obtain ⟨cx, cy⟩ := lower x hx y hy h
      simp only [h, if_true]
      exact Nat.mul_le_mul cx cy
    · simp [h]
  · unfold witnesses pentagons pairs
    simp only [← sum_add_distrib]
    apply sum_le_sum
    intro x hx
    apply sum_le_sum
    intro y hy
    by_cases h : A x y = true
    · obtain ⟨cx, cy⟩ := lower x hx y hy h
      simp only [h, if_true]
      calc
        common x + common y = (common x - 1) + (common y - 1) + 2 := by omega
        _ ≤ ((common x - 1) + 1) * ((common y - 1) + 1) + 1 := by nlinarith
        _ = common x * common y + 1 := by rw [Nat.sub_add_cancel cx, Nat.sub_add_cancel cy]
    · simp [h]

end Erdos23Catalogue
