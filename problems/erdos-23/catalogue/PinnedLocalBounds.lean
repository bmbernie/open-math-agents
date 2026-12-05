import PentagonProfiles

/-! Profile-count constraints from independence, saturation and an induced pentagon. -/

namespace Erdos23Catalogue

open Erdos23Enumeration Finset

theorem independent_union_of_shared_neighbor {n : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A) (S T : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, A x y = false)
    (hST : ∀ x ∈ S, ∀ y ∈ T, A x y = false)
    (shared : ∀ x ∈ T, ∀ y ∈ T, ∃ z, A z x = true ∧ A z y = true) :
    ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, A x y = false := by
  intro x hx y hy
  rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
  · exact hS x hx y hy
  · exact hST x hx y hy
  · simpa [hs y x] using hST y hy x hx
  · obtain ⟨z, hzX, hzY⟩ := shared x hx y hy
    cases hxy : A x y
    · rfl
    · exact (Bool.false_ne_true ((ht z x y hzX hxy).symm.trans hzY)).elim

theorem strict_majorities_intersect {V : Type*} [DecidableEq V] {U X Y : Finset V}
    (hx : X ⊆ U) (hy : Y ⊆ U) (largeX : U.card < 2 * X.card) (largeY : U.card < 2 * Y.card) :
    (X ∩ Y).Nonempty := by
  by_contra hd
  have hull := card_le_card (union_subset hx hy)
  have sum := card_union_add_card_inter X Y
  rw [not_nonempty_iff_eq_empty.mp hd, card_empty, add_zero] at sum
  omega

theorem independent_union_of_majority {n : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A) (U S T : Finset (Fin n))
    (hS : ∀ x ∈ S, ∀ y ∈ S, A x y = false)
    (hST : ∀ x ∈ S, ∀ y ∈ T, A x y = false)
    (hT : ∀ x ∈ T, U.card < 2 * (U.filter fun y => A y x = true).card) :
    ∀ x ∈ S ∪ T, ∀ y ∈ S ∪ T, A x y = false := by
  apply independent_union_of_shared_neighbor hs ht S T hS hST
  intro x hx y hy
  obtain ⟨z, hz⟩ := strict_majorities_intersect (filter_subset _ _) (filter_subset _ _) (hT x hx) (hT y hy)
  exact ⟨z, (mem_filter.mp (mem_inter.mp hz).1).2, (mem_filter.mp (mem_inter.mp hz).2).2⟩

theorem independent_majority_card {n cap : ℕ} {A : AdjMatrix n}
    (hs : Symmetric A) (ht : TriangleFree A)
    (hcap : ∀ B : Finset (Fin n), (∀ x ∈ B, ∀ y ∈ B, A x y = false) → B.card ≤ cap)
    (U S T : Finset (Fin n)) (hdisj : Disjoint S T)
    (hS : ∀ x ∈ S, ∀ y ∈ S, A x y = false)
    (hST : ∀ x ∈ S, ∀ y ∈ T, A x y = false)
    (hT : ∀ x ∈ T, U.card < 2 * (U.filter fun y => A y x = true).card) :
    S.card + T.card ≤ cap := by
  simpa only [card_union_of_disjoint hdisj] using
    hcap (S ∪ T) (independent_union_of_majority hs ht U S T hS hST hT)

theorem common_neighbor_outside {n : ℕ} {A : AdjMatrix n}
    (sat : ∀ i j, i ≠ j → A i j = false → ∃ z, A i z = true ∧ A j z = true)
    (S : Finset (Fin n)) {x i : Fin n} (hx : x ∉ S) (hi : i ∈ S)
    (hn : A i x = false) (hroot : ∀ z ∈ S, ¬(A i z = true ∧ A x z = true)) :
    1 ≤ (Sᶜ.filter fun z => A i z = true ∧ A x z = true).card := by
  obtain ⟨z, hz⟩ := sat i x (fun h => hx (h ▸ hi)) hn
  exact card_pos.mpr ⟨z, mem_filter.mpr ⟨mem_compl.mpr fun h => hroot z h hz, hz⟩⟩

theorem degreeFour_unique_with_deficit {n : ℕ} {A : AdjMatrix n} {v : Fin n}
    (T : Finset (Fin n)) (hT : T.card = 4) (neighbors : ∀ x ∈ T, A v x = true)
    (hfour : degree A v = 4 → 5 ≤ (univ.filter fun x =>
      (univ.filter fun y => A v y && A x y).card = 1).card) :
    5 ≤ (univ.filter fun x => (T.filter fun y => A x y = true).card = 1).card +
      5 * (degree A v - 4) := by
  let N : Finset (Fin n) := univ.filter fun x => A v x = true
  have hN : N.card = degree A v := by
    unfold N degree
    exact (sum_boole (R := ℕ) (fun x => A v x = true) univ).symm
  have subset : T ⊆ N := fun x hx => mem_filter.2 ⟨mem_univ _, neighbors x hx⟩
  have lower : 4 ≤ degree A v := by simpa only [hT, hN] using card_le_card subset
  by_cases hd : degree A v = 4
  · have eq : T = N := eq_of_subset_of_card_le subset (by omega)
    have heq (x : Fin n) : T.filter (fun y => A x y = true) = univ.filter (fun y => A v y && A x y) := by
      ext y
      simp [eq, N]
    simpa [heq, hd] using hfour hd
  · omega

def pentagonDegree {n : ℕ} (A : AdjMatrix n) (root : Fin 5 ↪ Fin n) (x : Fin n) : ℕ :=
  (univ.filter fun i => A (root i) x = true).card

/-- A vertex with no pentagon neighbors contributes twice, and one neighbor contributes once. -/
theorem pentagon_poor_profiles {n : ℕ} (hn : 2 ≤ n) {A : AdjMatrix n}
    (noPair : NoPentagonDeletionPair A) (hs : Symmetric A) (ht : TriangleFree A)
    (root : Fin 5 ↪ Fin n) (he : ∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j)
    (excludedThree : (∀ x, 0 < pentagonDegree A root x) →
      (univ.filter fun x => pentagonDegree A root x = 1).card ≠ 3) :
    4 ≤ (univ.filter fun x => pentagonDegree A root x < 2).card +
      (univ.filter fun x => pentagonDegree A root x = 0).card := by
  have poor := noPair.profileBound hn hs ht root he
  change 3 ≤ (univ.filter fun x => pentagonDegree A root x < 2).card at poor
  by_cases noZero : (univ.filter fun x => pentagonDegree A root x = 0).card = 0
  · have positive (x : Fin n) : 0 < pentagonDegree A root x := by
      by_contra! zid
      have member : x ∈ (univ.filter fun y => pentagonDegree A root y = 0) :=
        mem_filter.mpr ⟨mem_univ _, by omega⟩
      have := card_pos.mpr ⟨x, member⟩
      omega
    have counts : (univ.filter fun x => pentagonDegree A root x < 2) =
        (univ.filter fun x => pentagonDegree A root x = 1) := by
      ext x
      simp only [mem_filter, mem_univ, true_and]
      have := positive x
      omega
    have hthree := excludedThree positive
    rw [← counts] at hthree
    omega
  · omega

end Erdos23Catalogue
