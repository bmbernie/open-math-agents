import IndependentCoreHighEleven

/-! Intersecting balanced four-vertex profiles in a fourteen-vertex core. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem degreeOn_union (G : SimpleGraph V) {A B : Finset V} (dis : Disjoint A B) (y : V) :
    degreeOn G (A ∪ B) y = degreeOn G A y+degreeOn G B y :=
  sum_union dis

theorem degreeOn_cap (G : SimpleGraph V) (I : Finset V) (y : V) : degreeOn G I y ≤ I.card := by
  rw [← coreProfile_card_eq_degreeOn]
  exact card_le_card (filter_subset ..)

theorem zero_from_independent (G : SimpleGraph V) {I A : Finset V}
    (ind : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (sub : A ⊆ I) {y : V} (hy : y ∈ I) :
    degreeOn G A y = 0 :=
  sum_eq_zero fun z hz => by simp [w, ind y hy z (sub hz)]

theorem all_of_full_degree (G : SimpleGraph V) (I : Finset V) {y : V}
    (full : degreeOn G I y = I.card) : ∀ z ∈ I, G.Adj y z := by
  have equal : coreProfile G I y = I :=
    eq_of_subset_of_card_le (filter_subset ..) (by rw [coreProfile_card_eq_degreeOn, full])
  intro z hz
  have member : z ∈ coreProfile G I y := by simpa only [equal] using hz
  exact (mem_filter.mp member).2

theorem neighbor_of_degree_pos (G : SimpleGraph V) (I : Finset V) {y : V}
    (positive : 0 < degreeOn G I y) : ∃ z ∈ I, G.Adj y z := by
  rw [← coreProfile_card_eq_degreeOn] at positive
  obtain ⟨z,hz⟩ := card_pos.mp positive
  exact ⟨z,(mem_filter.mp hz).1,(mem_filter.mp hz).2⟩

theorem degree_mass_union (G : SimpleGraph V) {A B : Finset V} (dis : Disjoint A B) :
    (∑ y ∈ A ∪ B, degreeOn G (A ∪ B) y) =
      (∑ y ∈ A, degreeOn G A y) + 2*(∑ y ∈ B, degreeOn G A y) +
        (∑ y ∈ B, degreeOn G B y) := by
  simp only [degreeOn_union G dis, sum_union dis, sum_add_distrib]
  rw [degree_incidence_transpose G B A]
  omega

theorem balanced_four_profiles_eq (G : SimpleGraph V) (T I J : Finset V)
    (tf : G.CliqueFree 3) (size : T.card = 14) (e : 28 ≤ (G.induce (T : Set V)).edgeFinset.card)
    (iCard : I.card = 4) (jCard : J.card = 4) (isub : I ⊆ T) (jsub : J ⊆ T)
    (iInd : ∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) (jInd : ∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b)
    (ib : ∀ y ∈ T, y ∉ I → degreeOn G I y = 2)
    (jb : ∀ y ∈ T, y ∉ J → degreeOn G J y = 2)
    (both : (I ∩ J).Nonempty) (sharedCap : ∀ y ∈ I ∩ J, degreeOn G T y ≤ 7) :
    I = J := by
  classical
  let A := I ∩ J
  let X := I \ J
  let Y := J \ I
  let U := I ∪ J
  let R := T \ U
  have ai : A ⊆ I := inter_subset_left
  have aj : A ⊆ J := inter_subset_right
  have xi : X ⊆ I := sdiff_subset
  have yj : Y ⊆ J := sdiff_subset
  have uT : U ⊆ T := union_subset isub jsub
  have rT : R ⊆ T := sdiff_subset
  have iAx : A ∪ X = I := by ext y; simp [A,X]; tauto
  have jAy : A ∪ Y = J := by ext y; simp [A,Y]; tauto
  have uIy : I ∪ Y = U := by ext y; simp [U,Y]
  have cover : U ∪ R = T := union_sdiff_of_subset uT
  have aX : Disjoint A X := disjoint_left.mpr fun _ ha hx => (mem_sdiff.mp hx).2 (aj ha)
  have aY : Disjoint A Y := disjoint_left.mpr fun _ ha hy => (mem_sdiff.mp hy).2 (ai ha)
  have iY : Disjoint I Y := disjoint_sdiff
  have uR : Disjoint U R := disjoint_sdiff
  have cx : A.card+X.card = 4 := by rw [← card_union_of_disjoint aX, iAx, iCard]
  have cy : A.card+Y.card = 4 := by rw [← card_union_of_disjoint aY, jAy, jCard]
  have cu : U.card = 4+Y.card := by rw [← uIy, card_union_of_disjoint iY, iCard]
  have cr : U.card+R.card = 14 := by rw [← card_union_of_disjoint uR, cover, size]
  have yToX (y : V) (hy : y ∈ Y) : degreeOn G X y = 2 := by
    have toI := ib y (jsub (yj hy)) (mem_sdiff.mp hy).2
    rw [← iAx, degreeOn_union G aX, zero_from_independent G jInd aj (yj hy), zero_add] at toI
    exact toI
  have xToY (y : V) (hy : y ∈ X) : degreeOn G Y y = 2 := by
    have toJ := jb y (isub (xi hy)) (mem_sdiff.mp hy).2
    rw [← jAy, degreeOn_union G aY, zero_from_independent G iInd ai (xi hy), zero_add] at toJ
    exact toJ
  have rParts (z : V) (hz : z ∈ R) :
      degreeOn G A z+degreeOn G X z = 2 ∧ degreeOn G A z+degreeOn G Y z = 2 := by
    have out := (mem_sdiff.mp hz).2
    have toI := ib z (rT hz) (fun hi => out (mem_union_left J hi))
    have toJ := jb z (rT hz) (fun hj => out (mem_union_right I hj))
    rw [← iAx, degreeOn_union G aX] at toI
    rw [← jAy, degreeOn_union G aY] at toJ
    exact ⟨toI,toJ⟩
  by_contra different
  have aPos : 1 ≤ A.card := card_pos.mpr both
  have yNonempty : Y.Nonempty := by
    by_contra hn
    have empty : Y = ∅ := not_nonempty_iff_eq_empty.mp hn
    have same : J = I := by
      apply eq_of_subset_of_card_le
      · intro y hy
        by_contra hi
        have mem : y ∈ Y := mem_sdiff.mpr ⟨hy,hi⟩
        simp [empty] at mem
      · rw [iCard,jCard]
    exact different same.symm
  obtain ⟨y,hy⟩ := yNonempty
  have xLarge : 2 ≤ X.card := yToX y hy ▸ degreeOn_cap G X y
  have cases : A.card = 1 ∨ A.card = 2 := by omega
  rcases cases with one | two
  · have xThree : X.card = 3 := by omega
    have yThree : Y.card = 3 := by omega
    have rSeven : R.card = 7 := by omega
    have full (z : V) (hz : z ∈ R) : degreeOn G A z = 1 := by
      have capA := degreeOn_cap G A z
      obtain ⟨toI,toJ⟩ := rParts z hz
      by_contra hn
      have twoX : degreeOn G X z = 2 := by omega
      have twoY : degreeOn G Y z = 2 := by omega
      obtain ⟨v,hv,adj⟩ := neighbor_of_degree_pos G X (show 0 < degreeOn G X z by omega)
      have bound := Erdos23Dense.degreeOn_sum_of_adj_le_card G tf Y adj
      rw [xToY v hv, yThree, twoY] at bound
      omega
    obtain ⟨a,ha⟩ := both
    have near : R ⊆ coreProfile G T a := by
      intro z hz
      have adj := all_of_full_degree G A ((full z hz).trans one.symm) a ha
      exact mem_filter.mpr ⟨rT hz,adj.symm⟩
    have zeroR (z : V) (hz : z ∈ R) : degreeOn G R z = 0 :=
      zero_from_independent G (coreProfile_independent G tf T a) near (near hz)
    have toU (z : V) (hz : z ∈ R) : degreeOn G U z = 3 := by
      have toI := ib z (rT hz) (fun hi => (mem_sdiff.mp hz).2 (mem_union_left J hi))
      obtain ⟨_,toJ⟩ := rParts z hz
      rw [full z hz] at toJ
      rw [← uIy, degreeOn_union G iY, toI]
      omega
    have sumR : (∑ z ∈ R, degreeOn G U z) = 21 := by
      have sum := sum_congr (s₁ := R) rfl toU
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, rSeven] at sum
      exact sum
    have sumRzero : (∑ z ∈ R, degreeOn G R z) = 0 := sum_eq_zero zeroR
    have zeroI : (∑ z ∈ I, degreeOn G I z) = 0 :=
      sum_eq_zero fun z hz => zero_from_independent G iInd (by rfl) hz
    have zeroY : (∑ z ∈ Y, degreeOn G Y z) = 0 :=
      sum_eq_zero fun z hz => zero_from_independent G jInd yj (yj hz)
    have toI (z : V) (hz : z ∈ Y) : degreeOn G I z = 2 :=
      ib z (jsub (yj hz)) (mem_sdiff.mp hz).2
    have cross : (∑ z ∈ Y, degreeOn G I z) = 6 := by
      have sum := sum_congr (s₁ := Y) rfl toI
      simp only [sum_const, nsmul_eq_mul, Nat.cast_id, yThree] at sum
      exact sum
    have sumU : (∑ z ∈ U, degreeOn G U z) = 12 := by
      rw [← uIy, degree_mass_union G iY, zeroI, zeroY, cross]
    have total := induced_degree_sum G T
    rw [← cover, degree_mass_union G uR, sumU, sumR, sumRzero, cover] at total
    omega
  · have xTwo : X.card = 2 := by omega
    have rEight : R.card = 8 := by omega
    have full (z : V) (hz : z ∈ R) : degreeOn G A z = 2 := by
      obtain ⟨toI,toJ⟩ := rParts z hz
      by_contra hn
      have xp : 0 < degreeOn G X z := by omega
      have yp : 0 < degreeOn G Y z := by omega
      obtain ⟨u,hu,adjU⟩ := neighbor_of_degree_pos G X xp
      obtain ⟨v,hv,adjV⟩ := neighbor_of_degree_pos G Y yp
      have adjUV := all_of_full_degree G X ((yToX v hv).trans xTwo.symm) u hu
      exact tf {z,u,v} (is3Clique_triple_iff.mpr ⟨adjU,adjV,adjUV.symm⟩)
    obtain ⟨a,ha⟩ := both
    have near : R ⊆ coreProfile G T a := by
      intro z hz
      have adj := all_of_full_degree G A ((full z hz).trans two.symm) a ha
      exact mem_filter.mpr ⟨rT hz,adj.symm⟩
    have lower := card_le_card near
    rw [rEight, coreProfile_card_eq_degreeOn] at lower
    have upper := sharedCap a ha
    omega

end N5Reduction
