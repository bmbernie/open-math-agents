import Erdos23DegreeSeven91

/-! Restrict degree-nine neighborhoods in a 91-edge graph of minimum degree six. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem clipped_profile_tangent (d x : ℕ) (dlo : 3 ≤ d) (dhi : d ≤ 9) (xlo : 1 ≤ x) :
    3*d+6 ≤ x*(d+2-2*x)+6*x+(if x = 1 then 2*d else 0)+(if x = 2 then d-2 else 0) := by
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ 6 ≤ x by omega)
    with rfl | rfl | rfl | rfl | rfl | tail
  · interval_cases d <;> decide
  · interval_cases d <;> decide
  · interval_cases d <;> decide
  · interval_cases d <;> decide
  · interval_cases d <;> decide
  · omega

set_option maxHeartbeats 500000 in
theorem neighborhood_tangent_with_edge_count (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : ℕ) (edges : G.edgeFinset.card = m) (enough : 23 ≤ m) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 3 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V)
    (positiveProfiles : ∀ a ∈ (G.neighborFinset v)ᶜ.erase v, 1 ≤ degreeOn G (G.neighborFinset v) a) :
    let S := G.neighborFinset v
    let R := (Sᶜ : Finset V).erase v
    let x := degreeOn G S
    let D := G.degree v
    let H := ∑ a ∈ S, G.degree a
    6*m+144 ≤ (m-23)*D+(10-D)*H+2*(∑ a ∈ R.filter (fun a => x a = 1), G.degree a)+
      (∑ a ∈ R.filter (fun a => x a = 2), (G.degree a-2)) := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let D := G.degree v
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let Q := R.filter (fun a => x a = 1)
  let Y := R.filter (fun a => x a = 2)
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = D := G.card_neighborFinset_eq_degree v
  have vT : v ∈ T := by simp [T,S]
  have rCard : R.card = 24-D := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,sCard]
    have h : Fintype.card V = 25 := by decide
    rw [h]
    omega
  have hEq : H+e=m := (core_edges_and_degrees G S ind).trans edges
  have vx : x v = D := by
    change degreeOn G S v = D
    rw [← coreProfile_card_eq_degreeOn]
    have same : coreProfile G S v = S := by ext a; simp [coreProfile,S]
    rw [same,sCard]
  have xTotal : (∑ a ∈ R, x a)+D = H := by
    have h := sum_erase_add (s := T) x vT
    rw [vx,complementary_degree_sum G S ind] at h
    exact h
  have dTotal : H+(∑ a ∈ R, G.degree a)+D = 2*m := by
    have h := sum_erase_add (s := T) (fun a => G.degree a) vT
    change (∑ a ∈ R, G.degree a)+D = ∑ a ∈ T, G.degree a at h
    have sum : H+(∑ a ∈ T, G.degree a) = 2*m := by
      change (∑ a ∈ S, G.degree a)+(∑ a ∈ Sᶜ, G.degree a) = 2*m
      rw [sum_add_sum_compl,G.sum_degrees_eq_twice_card_edges,edges]
    omega
  have point (a : V) (ha : a ∈ R) :
      3*G.degree a+6 ≤ x a*coreMixedGain G S a+6*x a+
        (if x a = 1 then 2*G.degree a else 0)+(if x a = 2 then G.degree a-2 else 0) := by
    have split := degreeOn_parts G S a
    have eq : coreMixedGain G S a = G.degree a+2-2*x a := by
      change degreeOn G T a+2-x a = G.degree a+2-2*x a
      change x a+degreeOn G T a = G.degree a at split
      omega
    rw [eq]
    exact clipped_profile_tangent _ _ (minimum a) (maximum a) (positiveProfiles a ha)
  have pivotMinimum : 3 ≤ D := minimum v
  let scoreOne := 2*(∑ a ∈ Q, G.degree a)
  let scoreTwo := ∑ a ∈ Y, (G.degree a-2)
  have lower := sum_le_sum (s := R) point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,rCard,← mul_sum,← sum_filter] at lower
  change 3*(∑ a ∈ R, G.degree a)+(24-D)*6 ≤ (∑ a ∈ R, x a*coreMixedGain G S a)+
    6*(∑ a ∈ R, x a)+scoreOne+scoreTwo at lower
  have remainder : (∑ a ∈ R, x a*coreMixedGain G S a) = ∑ a ∈ T, x a*coreMixedGain G S a := by
    have split := degreeOn_parts G S v
    have zero : coreMixedGain G S v = 0 := by
      change degreeOn G T v+2-x v = 0
      change x v+degreeOn G T v = G.degree v at split
      omega
    have h := sum_erase_add (s := T) (fun a => x a*coreMixedGain G S a) vT
    simpa only [zero,mul_zero,add_zero] using h
  rw [remainder] at lower
  have upper := core_clipped_sum G S tf ind bad
  rw [sCard] at upper
  change 26*D+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ D*e+H at upper
  change 6*m+144 ≤ (m-23)*D+(10-D)*H+scoreOne+scoreTwo
  have cap : D ≤ 9 := maximum v
  interval_cases D <;> simp only [Nat.reduceSub] at lower upper dTotal xTotal ⊢ <;> omega

theorem neighborhood_tangent_of_positive_profiles_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) (_degree : 7 ≤ G.degree v)
    (positiveProfiles : ∀ a ∈ (G.neighborFinset v)ᶜ.erase v, 1 ≤ degreeOn G (G.neighborFinset v) a) :
    let S := G.neighborFinset v
    let R := (Sᶜ : Finset V).erase v
    let x := degreeOn G S
    let D := G.degree v
    let H := ∑ a ∈ S, G.degree a
    690 ≤ 68*D+(10-D)*H+2*(∑ a ∈ R.filter (fun a => x a = 1), G.degree a)+
      (∑ a ∈ R.filter (fun a => x a = 2), (G.degree a-2)) := by
  exact neighborhood_tangent_with_edge_count G tf 91 m (by decide) bad
    (fun a => (by decide : 3 ≤ 6).trans (minimum a)) maximum v positiveProfiles

theorem neighborhood_tangent_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) (degree : 7 ≤ G.degree v)
    (large : 60 ≤ ∑ a ∈ G.neighborFinset v, G.degree a) :
    let S := G.neighborFinset v
    let R := (Sᶜ : Finset V).erase v
    let x := degreeOn G S
    let D := G.degree v
    let H := ∑ a ∈ S, G.degree a
    690 ≤ 68*D+(10-D)*H+2*(∑ a ∈ R.filter (fun a => x a = 1), G.degree a)+
      (∑ a ∈ R.filter (fun a => x a = 2), (G.degree a-2)) := by
  let S := G.neighborFinset v
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have bal := (core_edges_and_degrees G S ind).trans m
  apply neighborhood_tangent_of_positive_profiles_91 G tf m bad minimum maximum v degree
  intro a ha
  have sw := independentCore_cross_switch_bound G S {a} ind (by simp)
    (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
  simp only [sum_singleton] at sw
  have := minimum a
  change 60 ≤ ∑ a ∈ S, G.degree a at large
  change 1 ≤ degreeOn G S a
  omega

set_option maxHeartbeats 750000 in
/-- Large neighbor degree mass forces a profitable switch around a degree-nine vertex. -/
theorem degree_nine_neighbor_mass_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) (dv : G.degree v = 9) :
    let S := G.neighborFinset v
    let R := (Sᶜ : Finset V).erase v
    let H := ∑ a ∈ S, G.degree a
    let B := R.filter (fun a => G.degree a = 6)
    H ≤ 61 ∧ (H = 61 → 3 ≤ B.card) ∧ (H = 60 → 1 ≤ B.card) := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let B := R.filter (fun a => G.degree a = 6)
  let Y := R.filter (fun a => x a = 2)
  let Q := R.filter (fun a => x a = 1)
  let P := Y.filter (fun a => 7 ≤ G.degree a)
  let B₂ := Y.filter (fun a => ¬ 7 ≤ G.degree a)
  change H ≤ 61 ∧ (H = 61 → 3 ≤ B.card) ∧ (H = 60 → 1 ≤ B.card)
  by_cases relevant : 60 ≤ H
  swap
  · exact ⟨by omega,by omega,by omega⟩
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have swOne (a : V) (ha : a ∈ R) : 26+G.degree a ≤ e+2*x a := by
    have sw := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simpa only [sum_singleton] using sw
  let scoreOne := 2*(∑ a ∈ Q, G.degree a)
  let scoreTwo := ∑ a ∈ Y, (G.degree a-2)
  have massBound := neighborhood_tangent_91 G tf m bad minimum maximum v (by omega) relevant
  change 690 ≤ 68*G.degree v+(10-G.degree v)*H+scoreOne+scoreTwo at massBound
  rw [dv] at massBound
  have budget : 78 ≤ H+scoreOne+scoreTwo := by omega
  have pMem {a : V} (ha : a ∈ P) : a ∈ R ∧ x a = 2 ∧ 7 ≤ G.degree a := by
    obtain ⟨hy,degree⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,degree⟩
  have bMem {a : V} (ha : a ∈ B₂) : a ∈ R ∧ x a = 2 ∧ G.degree a = 6 := by
    obtain ⟨hy,degree⟩ := mem_filter.mp ha
    have := minimum a
    exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,by omega⟩
  have lowSub : B₂ ⊆ B := fun _ ha => mem_filter.mpr ⟨(bMem ha).1,(bMem ha).2.2⟩
  have lowCard := card_le_card lowSub
  have switchPair {a b : V} (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b) :
      26+G.degree a+G.degree b ≤ e+2*(x a+x b)+2 :=
    cross_pair_switch_bound G S ind bad (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne
  have shortAdj {a b : V} (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b)
      (gain : e+2*(x a+x b) < 26+G.degree a+G.degree b) : G.Adj a b := by
    by_contra no
    have inT : ({a,b} : Finset V) ⊆ T :=
      insert_subset (mem_of_mem_erase ha) (singleton_subset_iff.mpr (mem_of_mem_erase hb))
    have sw := independentCore_cross_switch_bound G S {a,b} ind
      (independent_pair_of_nonadjacent G no) inT bad
    rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton] at sw
    change 26+(G.degree a+G.degree b) ≤ e+2*(x a+x b) at sw
    omega
  have cliqueSize (U : Finset V) (clique : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Adj a b) :
      U.card ≤ 2 := by
    by_contra! more
    obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 3 ≤ U.card by omega)
    exact tf A ⟨fun _ ha _ hb ne => clique _ (sub ha) _ (sub hb) ne,size⟩
  have one (a : V) (ha : a ∈ Q) : H+G.degree a ≤ 67 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    have sw := swOne a haR
    omega
  have two (a : V) (ha : a ∈ Y) : H+G.degree a ≤ 69 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    have sw := swOne a haR
    omega
  have qOne : Q.card ≤ 1 := by
    by_contra! more
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp more
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    obtain ⟨hbR,xb⟩ := mem_filter.mp hb
    have sw := switchPair haR hbR ne
    have := minimum a
    have := minimum b
    omega
  have qBound (d : ℕ) (bound : ∀ a ∈ Q, G.degree a ≤ d) : scoreOne ≤ 2*(Q.card*d) := by
    have h := sum_le_sum (s := Q) bound
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at h
    exact Nat.mul_le_mul_left 2 h
  have scoreY : scoreTwo ≤ 7*P.card+4*B₂.card := by
    have whole := sum_filter_add_sum_filter_not Y (fun a => 7 ≤ G.degree a)
      (fun a => G.degree a-2)
    change (∑ a ∈ P, (G.degree a-2))+(∑ a ∈ B₂, (G.degree a-2)) = scoreTwo at whole
    have up := sum_le_sum (s := P) fun a _ => show G.degree a-2 ≤ 7 by have := maximum a; omega
    have low : (∑ a ∈ B₂, (G.degree a-2)) = B₂.card*4 := by
      rw [sum_congr rfl fun a ha => by rw [(bMem ha).2.2],sum_const,nsmul_eq_mul,Nat.cast_id]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at up
    omega
  have qZero (h : 62 ≤ H) : scoreOne = 0 := by
    have empty : Q = ∅ := eq_empty_iff_forall_notMem.mpr fun a ha => by
      have := one a ha
      have := minimum a
      omega
    simp [scoreOne,empty]
  have pTwo : P.card ≤ 2 := by
    apply cliqueSize
    intro a ha b hb ne
    obtain ⟨haR,xa,da⟩ := pMem ha
    obtain ⟨hbR,xb,db⟩ := pMem hb
    exact shortAdj haR hbR ne (by omega)
  have pOne (h : 62 ≤ H) : P.card ≤ 1 := by
    by_contra! more
    obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp more
    obtain ⟨haR,xa,da⟩ := pMem ha
    obtain ⟨hbR,xb,db⟩ := pMem hb
    have sw := switchPair haR hbR ne
    omega
  have pZero (h : 63 ≤ H) : P.card = 0 := by
    by_contra no
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    have bound := two a (mem_filter.mp ha).1
    have low := (pMem ha).2.2
    omega
  have bTwo (h : 62 ≤ H) : B₂.card ≤ 2 := by
    apply cliqueSize
    intro a ha b hb ne
    obtain ⟨haR,xa,da⟩ := bMem ha
    obtain ⟨hbR,xb,db⟩ := bMem hb
    exact shortAdj haR hbR ne (by omega)
  have bZero (h : 64 ≤ H) : B₂.card = 0 := by
    by_contra no
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
    have bound := two a (mem_filter.mp ha).1
    have low := (bMem ha).2.2
    omega
  have hp : H ≤ 61 := by
    by_contra! h
    have hz := qZero (by omega)
    rcases (show H = 62 ∨ H = 63 ∨ 64 ≤ H by omega) with h₁ | h₁ | h₁
    · have := pOne (by omega)
      have := bTwo (by omega)
      omega
    · have := pZero (by omega)
      have := bTwo (by omega)
      omega
    · have := pZero (by omega)
      have := bZero (by omega)
      have eNonzero := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
      simp only [sum_empty,add_zero,mul_zero] at eNonzero
      change 26 ≤ e at eNonzero
      omega
  refine ⟨hp,?_,?_⟩
  · intro he
    by_contra! bFew
    have qLow := qBound 6 (fun a ha => by have := one a ha; omega)
    by_cases empty : Q.card = 0
    · by_cases pSmall : P.card ≤ 1
      · omega
      · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < P.card by omega)
        obtain ⟨haR,xa,da⟩ := pMem ha
        obtain ⟨hbR,xb,db⟩ := pMem hb
        have edge := shortAdj haR hbR ab (by omega)
        have none : B₂.card = 0 := by
          by_contra h
          obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
          obtain ⟨hcR,xc,dc⟩ := bMem hc
          have ac : a ≠ c := fun h => by subst c; omega
          have bc : b ≠ c := fun h => by subst c; omega
          exact tf {a,b,c} (is3Clique_triple_iff.mpr
            ⟨edge,shortAdj haR hcR ac (by omega),shortAdj hbR hcR bc (by omega)⟩)
        omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      have da : G.degree a = 6 := by have := one a ha; have := minimum a; omega
      have inB : a ∈ B := mem_filter.mpr ⟨haR,da⟩
      have fewB : B₂.card ≤ 1 := by
        have notB₂ : a ∉ B₂ := fun h => by have := (bMem h).2.1; omega
        have sub : insert a B₂ ⊆ B := insert_subset inB lowSub
        have count := card_le_card sub
        rw [card_insert_of_notMem notB₂] at count
        omega
      have none : P.card = 0 := by
        by_contra h
        obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
        obtain ⟨hbR,xb,db⟩ := pMem hb
        have ne : a ≠ b := fun h => by subst b; omega
        have sw := switchPair haR hbR ne
        omega
      omega
  · intro he
    by_contra! bEmpty
    have qLow := qBound 7 (fun a ha => by have := one a ha; omega)
    by_cases empty : Q.card = 0
    · omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero empty)
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      have noLow : G.degree a ≠ 6 := fun d => by
        have mem : a ∈ B := mem_filter.mpr ⟨haR,d⟩
        have pos := card_pos.mpr ⟨a,mem⟩
        omega
      have da := minimum a
      have none : P.card = 0 := by
        by_contra h
        obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
        obtain ⟨hbR,xb,db⟩ := pMem hb
        have ne : a ≠ b := fun h => by subst b; omega
        have sw := switchPair haR hbR ne
        omega
      omega

theorem degree_nine_impossible_of_three_degree_six_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (few : (univ.filter (fun a => G.degree a = 6)).card ≤ 3)
    (v : V) (dv : G.degree v = 9) : False := by
  let S := G.neighborFinset v
  let R := (Sᶜ : Finset V).erase v
  let H := ∑ a ∈ S, G.degree a
  let L := S.filter (fun a => G.degree a = 6)
  let B := R.filter (fun a => G.degree a = 6)
  have sCard : S.card = 9 := (G.card_neighborFinset_eq_degree v).trans dv
  have allSix : L.card+B.card ≤ 3 := by
    have sub : L ∪ B ⊆ univ.filter (fun a => G.degree a = 6) := by
      intro a ha
      rcases mem_union.mp ha with ha | ha
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
      · exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp ha).2⟩
    have dis : Disjoint L B := disjoint_left.mpr (fun _ hl hb =>
      (mem_compl.mp (mem_of_mem_erase (mem_filter.mp hb).1)) (mem_filter.mp hl).1)
    have bound := (card_le_card sub).trans few
    rwa [card_union_of_disjoint dis] at bound
  have hLow : 63 ≤ H+L.card := by
    have point (a : V) : 7 ≤ G.degree a+(if G.degree a = 6 then 1 else 0) := by
      have := minimum a
      split <;> omega
    have h := sum_le_sum (s := S) (fun a _ => point a)
    simp only [sum_const,sum_add_distrib,nsmul_eq_mul,Nat.cast_id,sCard,← card_filter] at h
    exact h
  have mass : H ≤ 61 ∧ (H = 61 → 3 ≤ B.card) ∧ (H = 60 → 1 ≤ B.card) :=
    degree_nine_neighbor_mass_91 G tf m bad minimum maximum v dv
  rcases (show H = 60 ∨ H = 61 by omega) with h | h
  · have := mass.2.2 h
    omega
  · have := mass.2.1 h
    omega

theorem degree_nine_impossible_of_two_degree_six_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (few : (univ.filter (fun a => G.degree a = 6)).card ≤ 2)
    (v : V) (dv : G.degree v = 9) : False :=
  degree_nine_impossible_of_three_degree_six_91 G tf m bad minimum maximum (by omega) v dv

end N5Reduction

