import PentagonThreeCut
import PinnedLocalBounds
import CertifiedGraphRows

/-! The weighted poor-profile inequality for a twenty-five-vertex cut obstruction. -/

namespace Erdos23Catalogue

open Erdos23Enumeration Erdos23Finite Finset
open scoped Classical

private noncomputable def graphCutCost (G : SimpleGraph (Fin 25)) (c : Fin 25 → Bool) : ℕ :=
  ∑ i, ∑ j, if G.Adj i j ∧ c i = c j then 1 else 0

private theorem pentagonDegree_one_iff {A : AdjMatrix 25} (hs : Symmetric A)
    (root : Fin 5 ↪ Fin 25) (x : Fin 25) :
    pentagonDegree A root x = 1 ↔ ∃! i, A x (root i) = true := by
  let neighbors := univ.filter fun i : Fin 5 => A (root i) x = true
  change neighbors.card = 1 ↔ ∃! i, A x (root i) = true
  have mem_iff (i : Fin 5) : i ∈ neighbors ↔ A x (root i) = true := by
    simp [neighbors, hs x (root i)]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := card_eq_one.mp h
    refine ⟨i, (mem_iff i).mp (hi.symm ▸ mem_singleton_self i), fun j hj => ?_⟩
    have hm := (mem_iff j).mpr hj
    rwa [hi, mem_singleton] at hm
  · rintro ⟨i, hi, uniq⟩
    apply card_eq_one.mpr
    refine ⟨i, ?_⟩
    ext j
    rw [mem_iff, mem_singleton]
    exact ⟨uniq j, fun h => h.symm ▸ hi⟩

theorem pentagon_three_excluded {lo hi : ℕ} {A : AdjMatrix 25}
    (bad : CutObstruction 25 lo hi A) (root : Fin 5 ↪ Fin 25)
    (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j)
    (positive : ∀ x, 0 < pentagonDegree A root x) :
    (univ.filter fun x => pentagonDegree A root x = 1).card ≠ 3 := by
  let G : SimpleGraph (Fin 25) :=
    { Adj := fun x y => A x y = true
      symm := ⟨fun x y h => (bad.symmetric y x).trans h⟩
      loopless := ⟨fun x h => Bool.false_ne_true ((bad.loopless x).symm.trans h)⟩ }
  have tri : G.CliqueFree 3 := by
    intro S hS
    obtain ⟨i, j, k, _, _, _, rfl⟩ := card_eq_three.mp hS.card_eq
    obtain ⟨hij, hik, hjk⟩ := SimpleGraph.is3Clique_triple_iff.mp hS
    exact Bool.false_ne_true ((bad.triangleFree i j k hij hjk).symm.trans hik)
  have cycle (i : Fin 5) : G.Adj (root i) (root (i + 1)) := (he i (i + 1)).2 (Or.inl rfl)
  have dom (x : Fin 25) : ∃ i, G.Adj x (root i) := by
    obtain ⟨i, hi⟩ := card_pos.mp (positive x)
    exact ⟨i, (bad.symmetric x (root i)).trans (mem_filter.mp hi).2⟩
  intro hcount
  obtain ⟨p, q, r, hpq, hpr, hqr, hbad⟩ := card_eq_three.mp hcount
  have ex (x : Fin 25) : (∃! i, G.Adj x (root i)) ↔ x = p ∨ x = q ∨ x = r := by
    rw [← pentagonDegree_one_iff bad.symmetric root x]
    have hx : (x ∈ (univ.filter fun x => pentagonDegree A root x = 1)) ↔ x = p ∨ x = q ∨ x = r := by
      simp [hbad]
    simpa only [mem_filter, mem_univ, true_and] using hx
  obtain ⟨c, hcut⟩ := PentagonThree.cut_of_three_exceptions G tri root cycle dom
    p q r hpq hpr.symm hqr.symm ex
  have hcut' : graphCutCost G c ≤ 50 := hcut
  have hZ : (∑ i, ∑ j, if c i = c j then adjWeight A 1 i j else 0) =
      (graphCutCost G c : ℤ) := by
    simp only [graphCutCost, Nat.cast_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases ha : A i j = true
    · by_cases hc : c i = c j <;> simp [G, adjWeight, ha, hc]
    · have haf := Bool.eq_false_iff.mpr ha
      by_cases hc : c i = c j <;> simp [G, adjWeight, haf, hc]
  have h := bad.cutLower c
  rw [hZ] at h
  have upper : (graphCutCost G c : ℤ) ≤ 50 := by exact_mod_cast hcut'
  exact absurd (h.trans upper) (by decide)

theorem pentagon_poor_profiles_of_obstruction {lo hi : ℕ} {A : AdjMatrix 25}
    (bad : CutObstruction 25 lo hi A) (noPair : NoPentagonDeletionPair A)
    (root : Fin 5 ↪ Fin 25) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) :
    4 ≤ (univ.filter fun x => pentagonDegree A root x < 2).card +
      (univ.filter fun x => pentagonDegree A root x = 0).card :=
  pentagon_poor_profiles (by decide) noPair bad.symmetric bad.triangleFree root he
    (pentagon_three_excluded bad root he)

end Erdos23Catalogue
