import PinnedLocalBounds
import PinnedLocalSampling

/-! Evaluate the independent-set constraint on a conditioned profile row. -/

namespace Erdos23Catalogue.PinnedLocalSampling

open Erdos23Enumeration Erdos23Finite Finset

def majorityProfile {k : ℕ} (S U : Finset (Fin (k + 1))) (p : Fin (k + 1) → Bool) : Prop :=
  (∀ i ∈ S, p i = false) ∧ U.card < 2 * (U.filter fun i => p i = true).card

instance {k : ℕ} (S U : Finset (Fin (k + 1))) (p : Fin (k + 1) → Bool) :
    Decidable (majorityProfile S U p) := by
  unfold majorityProfile
  infer_instance

def independentContribution {k : ℕ} (allowed : (Fin (k + 1) → Bool) → Prop)
    [DecidablePred allowed] (p : Fin (k + 1) → Bool) : ℤ :=
  if allowed p then -1 else 0

theorem ambient_intersecting_nonnegative {n k cap : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A)
    (hcap : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, A x y = false) → T.card ≤ cap)
    (root : Fin (k + 1) ↪ Fin n) (S : Finset (Fin (k + 1)))
    (hS : ∀ i ∈ S, ∀ j ∈ S, A (root i) (root j) = false)
    (allowed : (Fin (k + 1) → Bool) → Prop) [DecidablePred allowed]
    (avoid : ∀ p, allowed p → ∀ i ∈ S, p i = false)
    (intersect : ∀ p q, allowed p → allowed q → ∃ i, p i = true ∧ q i = true) :
    0 ≤ ambient A root ((cap : ℤ) - S.card) (independentContribution allowed) (fun _ _ _ => 0) := by
  classical
  let R : Finset (Fin n) := univ.map root
  let S' := S.map root
  let T : Finset (Fin n) := Rᶜ.filter fun x => allowed (rootProfile A root x)
  have hS' : ∀ x ∈ S', ∀ y ∈ S', A x y = false := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hy
    exact hS i hi j hj
  have hd : Disjoint S' T := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨i, _, rfl⟩ := mem_map.mp hx
    exact mem_compl.mp (mem_filter.mp hy).1 (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have cross : ∀ x ∈ S', ∀ y ∈ T, A x y = false := by
    intro x hx y hy
    obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
    exact avoid _ (mem_filter.mp hy).2 i hi
  have shared : ∀ x ∈ T, ∀ y ∈ T, ∃ z, A z x = true ∧ A z y = true := by
    intro x hx y hy
    obtain ⟨i, hi, hj⟩ := intersect _ _ (mem_filter.mp hx).2 (mem_filter.mp hy).2
    exact ⟨root i, hi, hj⟩
  have hbound := hcap (S' ∪ T) (independent_union_of_shared_neighbor hs ht S' T hS' cross shared)
  rw [card_union_of_disjoint hd] at hbound
  change (S.map root).card + T.card ≤ cap at hbound
  rw [card_map] at hbound
  let align : ↥(Set.range root)ᶜ ≃ ↥(Rᶜ) := Equiv.subtypeEquivProp (by ext v; simp [R])
  have hcount (f : Fin n → ℤ) : (∑ x : ↥(Set.range root)ᶜ, f x.1) = ∑ x ∈ Rᶜ, f x :=
    (align.sum_comp (fun x => f x.1)).trans (sum_coe_sort _ _)
  have summed : (∑ x ∈ Rᶜ, independentContribution allowed (rootProfile A root x)) = -(T.card : ℤ) := by
    simp only [independentContribution, ← sum_filter, T, sum_const, nsmul_eq_mul, mul_neg, mul_one]
  unfold ambient
  simp only [sum_const_zero, add_zero]
  rw [hcount (fun x => independentContribution allowed (rootProfile A root x)), summed]
  omega

theorem ambient_majority_nonnegative {n k cap : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A)
    (hcap : ∀ T : Finset (Fin n), (∀ x ∈ T, ∀ y ∈ T, A x y = false) → T.card ≤ cap)
    (root : Fin (k + 1) ↪ Fin n) (S U : Finset (Fin (k + 1)))
    (hS : ∀ i ∈ S, ∀ j ∈ S, A (root i) (root j) = false) :
    0 ≤ ambient A root ((cap : ℤ) - S.card) (independentContribution (majorityProfile S U))
      (fun _ _ _ => 0) := by
  apply ambient_intersecting_nonnegative hs ht hcap root S hS (majorityProfile S U)
    (fun _ h => h.1)
  intro p q hp hq
  obtain ⟨i, hi⟩ := strict_majorities_intersect (filter_subset _ _) (filter_subset _ _) hp.2 hq.2
  exact ⟨i, (mem_filter.mp (mem_inter.mp hi).1).2, (mem_filter.mp (mem_inter.mp hi).2).2⟩

theorem ambient_outside_saturation {n k : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (hl : Loopless A)
    (sat : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true)
    (root : Fin (k + 1) ↪ Fin n) (i : Fin (k + 1)) (profile : Fin (k + 1) → Bool)
    (absent : profile i = false)
    (noCommon : ∀ j, profile j = true → A (root i) (root j) = false) :
    0 ≤ ambient A root 0 (fun p => if p = profile then -1 else 0)
      (fun p q edge => if p = profile ∧ q i = true ∧ edge = true then 1 else 0) := by
  apply ambient_nonnegative_of_vertices _ _ _ _ _ (by decide)
  intro x
  by_cases hx : rootProfile A root x.1 = profile
  · have hix : A (root i) x.1 = false := (congrFun hx i).trans absent
    obtain ⟨z, hiz, hxz⟩ := sat (root i) x.1 (fun eq => x.2 ⟨i, eq⟩) hix
    have outside : z ∈ (Set.range root)ᶜ := by
      rintro ⟨j, rfl⟩
      have hpx : profile j = true :=
        (congrFun hx j).symm.trans ((hs x.1 (root j)).symm.trans hxz)
      exact Bool.false_ne_true ((noCommon j hpx).symm.trans hiz)
    let y : ↥(Set.range root)ᶜ := ⟨z, outside⟩
    have hne : x ≠ y := by
      intro eq
      have hv : x.1 = z := congrArg Subtype.val eq
      rw [← hv, hl x.1] at hxz
      contradiction
    let f (u : ↥(Set.range root)ᶜ) : ℤ :=
      if x ≠ u then if rootProfile A root u.1 i = true ∧ A x.1 u.1 = true then 1 else 0 else 0
    have hit : f y = 1 := by simp [f, hne, rootProfile, y, hiz, hxz]
    have lower := single_le_sum (f := f) (fun u _ => by dsimp [f]; split_ifs <;> omega)
      (mem_univ y)
    rw [hit] at lower
    simpa [ambientVertex, hx, f, sub_eq_add_neg, add_comm] using sub_nonneg.mpr lower
  · simp [ambientVertex, hx]

def profileSize {k : ℕ} (p : Fin (k + 1) → Bool) : ℕ :=
  (univ.filter fun i => p i = true).card

private theorem degree_parts {n k : ℕ} {A : AdjMatrix n} (hs : Symmetric A) (hl : Loopless A)
    (root : Fin (k + 1) ↪ Fin n) (x : ↥(Set.range root)ᶜ) :
    (degree A x.1 : ℤ) = (profileSize (rootProfile A root x.1) : ℤ) +
      ∑ y : ↥(Set.range root)ᶜ, if x ≠ y then if A x.1 y.1 = true then 1 else 0 else 0 := by
  classical
  let d (y : Fin n) : ℤ := if A x.1 y = true then 1 else 0
  let R : Finset (Fin n) := univ.map root
  have inside : (profileSize (rootProfile A root x.1) : ℤ) = ∑ i, d (root i) := by
    unfold profileSize
    rw [← sum_boole]
    apply sum_congr rfl
    intro i _
    by_cases hi : A x.1 (root i) = true <;> simp [d, rootProfile, hs (root i) x.1, hi]
  have outside : (∑ y : ↥(Set.range root)ᶜ, if x ≠ y then if A x.1 y.1 = true then 1 else 0 else 0) =
      ∑ y : ↥(Rᶜ), d y.1 := by
    let align : ↥(Set.range root)ᶜ ≃ ↥(Rᶜ) := Equiv.subtypeEquivProp (by ext v; simp [R])
    rw [← align.sum_comp (fun y => d y.1)]
    apply sum_congr rfl
    intro y _
    change (if x ≠ y then if A x.1 y.1 = true then (1 : ℤ) else 0 else 0) = d y.1
    by_cases hy : x = y
    · subst y
      simp [d, hl x.1]
    · simp [d, hy]
  have total : (∑ i, d (root i)) + (∑ y ∈ Rᶜ, d y) = ∑ y, d y := by
    simpa only [R, sum_map, union_compl] using
      (sum_union (f := d) (disjoint_compl_right : Disjoint R Rᶜ)).symm
  rw [inside, outside, sum_coe_sort, total]
  unfold degree
  rw [Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  cases hi : A x.1 i <;> simp [d, hi]

theorem ambient_outside_degree {n k : ℕ} {A : AdjMatrix n} (hs : Symmetric A) (hl : Loopless A)
    (root : Fin (k + 1) ↪ Fin n) (target : Fin (k + 1) → Bool) (bound : ℕ) (sign : ℤ)
    (hdegree : ∀ x, 0 ≤ sign * ((degree A x : ℤ) - bound)) :
    0 ≤ ambient A root 0 (fun p => if p = target then sign * ((profileSize target : ℤ) - bound) else 0)
      (fun p _ edge => if p = target ∧ edge = true then sign else 0) := by
  apply ambient_nonnegative_of_vertices _ _ _ _ _ (by decide)
  intro x
  by_cases hx : rootProfile A root x.1 = target
  · have hsplit := degree_parts hs hl root x
    rw [hx] at hsplit
    unfold ambientVertex
    simp only [hx, if_true, true_and]
    have hterm (y : ↥(Set.range root)ᶜ) :
        (if x ≠ y then if A x.1 y.1 = true then sign else 0 else 0) =
          sign * (if x ≠ y then if A x.1 y.1 = true then (1 : ℤ) else 0 else 0) := by
      split_ifs <;> simp
    simp_rw [hterm, ← mul_sum]
    have hd := hdegree x.1
    rw [hsplit] at hd
    simpa only [sub_eq_add_neg, mul_add, add_assoc, add_left_comm, add_comm] using hd
  · simp [ambientVertex, hx]

end Erdos23Catalogue.PinnedLocalSampling
