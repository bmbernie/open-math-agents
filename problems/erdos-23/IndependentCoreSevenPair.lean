import IndependentCoreBalancedFour

/-! A pair of adjacent core vertices of degree seven gives a cut by using both neighborhoods. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem core_adjacent_seven_impossible (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 11) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (minimum : ∀ a, 4 ≤ G.degree a)
    (bad : ∀ c, 52 ≤ loss G c univ) (total : (∑ a ∈ S, G.degree a) ≤ 58)
    {y z a b : V} (hy : y ∈ Sᶜ) (hz : z ∈ Sᶜ)
    (dy : degreeOn G Sᶜ y = 7) (dz : degreeOn G Sᶜ z = 7)
    (ha : a ∈ S) (hb : b ∈ S) (hay : G.Adj a y) (hbz : G.Adj b z)
    (adj : G.Adj y z) : False := by
  classical
  let T := Sᶜ
  let A := coreProfile G T y
  let B := coreProfile G T z
  let I := coreProfile G T
  let c : Col := fun x => if x ∈ A then 0 else 1
  let cost (v : V) := min (((I v).filter (fun j => c j = 0)).card)
                              (((I v).filter (fun j => c j = 1)).card)
  have sizeT : T.card = 14 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have ab : a ≠ b := by
    intro h
    subst b
    exact tf {a,y,z} (is3Clique_triple_iff.mpr ⟨hay,hbz,adj⟩)
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro v hv hv'
    exact tf {y,z,v} (is3Clique_triple_iff.mpr ⟨adj,(mem_filter.mp hv).2,(mem_filter.mp hv').2⟩)
  have cardA : A.card = 7 := (coreProfile_card_eq_degreeOn G T y).trans dy
  have cardB : B.card = 7 := (coreProfile_card_eq_degreeOn G T z).trans dz
  have cover : A ∪ B = T := by
    have sub : A ∪ B ⊆ T := union_subset (filter_subset ..) (filter_subset ..)
    apply eq_of_subset_of_card_le sub
    rw [card_union_of_disjoint dis, cardA, cardB, sizeT]
  have under (x : V) (hx : x ∈ T) (notA : x ∉ A) : x ∈ B := by
    rw [← cover, mem_union] at hx
    exact hx.resolve_left notA
  have proper : loss G c T = 0 := by
    change (∑ x ∈ T, ∑ v ∈ T, mono G c x v) = 0
    refine sum_eq_zero (fun x hx => sum_eq_zero (fun v hv => ?_))
    by_cases hxA : x ∈ A <;> by_cases hvA : v ∈ A
    · simp [mono,c,hxA,hvA,w,coreProfile_independent G tf T y x hxA v hvA]
    · simp [mono,c,hxA,hvA]
    · simp [mono,c,hxA,hvA]
    · simp [mono,c,hxA,hvA,w,coreProfile_independent G tf T z x (under x hx hxA) v (under v hv hvA)]
  have aZero : cost a = 0 := by
    have empty : ((I a).filter (fun j => c j = 0)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,col⟩ := mem_filter.mp hx
      have inside : x ∈ A := by simpa [c] using col
      have yIn : y ∈ I a := mem_filter.mpr ⟨hy,hay⟩
      exact coreProfile_independent G tf T a y yIn x hx (mem_filter.mp inside).2
    simp [cost,empty]
  have bZero : cost b = 0 := by
    have empty : ((I b).filter (fun j => c j = 1)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hx,col⟩ := mem_filter.mp hx
      have notA : x ∉ A := by by_contra h; simp [c,h] at col
      have inside : x ∈ B := under x (mem_filter.mp hx).1 notA
      have zIn : z ∈ I b := mem_filter.mpr ⟨hz,hbz⟩
      exact coreProfile_independent G tf T b z zIn x hx (mem_filter.mp inside).2
    simp [cost,empty]
  have costBound (v : V) (hv : v ∈ S) : 2*cost v ≤ G.degree v := by
    have partition := card_filter_add_card_filter_not (s := I v) (p := fun x => c x = 0)
    have equal : (I v).filter (fun x => c x ≠ 0) = (I v).filter (fun x => c x = 1) := by
      ext x
      by_cases hx : x ∈ A <;> simp [c,hx]
    rw [equal, card_coreProfile_compl G S ind hv] at partition
    change _ + _ = G.degree v at partition
    have l := min_le_left (((I v).filter (fun j => c j = 0)).card)
                              (((I v).filter (fun j => c j = 1)).card)
    have r := min_le_right (((I v).filter (fun j => c j = 0)).card)
                              (((I v).filter (fun j => c j = 1)).card)
    change cost v ≤ _ at l r
    omega
  let R := (S.erase a).erase b
  have bR : b ∈ S.erase a := mem_erase.mpr ⟨Ne.symm ab,hb⟩
  have lift := coreProfile_loss G S ind bad c
  change 52 ≤ loss G c T+2*(∑ v ∈ S, cost v) at lift
  rw [proper, zero_add] at lift
  have aCost := sum_erase_add S cost ha
  have bCost := sum_erase_add (S.erase a) cost bR
  change (∑ v ∈ R, cost v)+cost b = ∑ v ∈ S.erase a, cost v at bCost
  have aDegree := sum_erase_add S (fun v => G.degree v) ha
  have bDegree := sum_erase_add (S.erase a) (fun v => G.degree v) bR
  change (∑ v ∈ R, G.degree v)+G.degree b = ∑ v ∈ S.erase a, G.degree v at bDegree
  have upper := sum_le_sum (s := R) fun v hv => costBound v (mem_erase.mp (mem_erase.mp hv).2).2
  rw [← mul_sum] at upper
  have := minimum a
  have := minimum b
  omega

end N5Reduction
