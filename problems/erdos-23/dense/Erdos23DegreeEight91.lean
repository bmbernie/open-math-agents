import Erdos23MinimumSix91

/-! Bound the degree mass of a seven- or eight-vertex neighborhood at 91 edges. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem degree_seven_or_eight_neighbor_mass_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) (dv : G.degree v = 7 ∨ G.degree v = 8) :
    (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 59 := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let Q := R.filter (fun a => x a = 1)
  let Y := R.filter (fun a => x a = 2)
  let P := Y.filter (fun a => 7 ≤ G.degree a)
  let B := Y.filter (fun a => ¬ 7 ≤ G.degree a)
  let scoreOne := 2*(∑ a ∈ Q, G.degree a)
  let scoreTwo := ∑ a ∈ Y, (G.degree a-2)
  change H ≤ 59
  by_contra! tooLarge
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have eLo : 26 ≤ e := by
    have empty := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simpa [e,T] using empty
  have norm := neighborhood_tangent_91 G tf m bad minimum maximum v (by omega) (show 60 ≤ H by omega)
  change 690 ≤ 68*G.degree v+(10-G.degree v)*H+scoreOne+scoreTwo at norm
  have budget : 146 ≤ 2*H+scoreOne+scoreTwo := by
    rcases dv with d | d <;> rw [d] at norm <;> omega
  have pMem {a : V} (ha : a ∈ P) : a ∈ R ∧ x a = 2 ∧ 7 ≤ G.degree a := by
    obtain ⟨hy,degree⟩ := mem_filter.mp ha
    exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,degree⟩
  have bMem {a : V} (ha : a ∈ B) : a ∈ R ∧ x a = 2 ∧ G.degree a = 6 := by
    obtain ⟨hy,degree⟩ := mem_filter.mp ha
    have := minimum a
    exact ⟨(mem_filter.mp hy).1,(mem_filter.mp hy).2,by omega⟩
  have bSub : B ⊆ Y := filter_subset ..
  have countY : P.card+B.card = Y.card := card_filter_add_card_filter_not (s := Y) (fun a => 7 ≤ G.degree a)
  have single (a : V) (ha : a ∈ R) : 26+G.degree a ≤ e+2*x a := by
    have sw := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simpa only [sum_singleton] using sw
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
  have independentSize (U : Finset V) (sub : U ⊆ Y)
      (free : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) : U.card ≤ 2 := by
    have h := independentCore_cross_switch_bound G S U ind free
      (fun _ ha => mem_of_mem_erase (mem_filter.mp (sub ha)).1) bad
    have cross : (∑ a ∈ U, x a) = U.card*2 := by
      rw [sum_congr rfl fun a ha => (mem_filter.mp (sub ha)).2,sum_const,nsmul_eq_mul,Nat.cast_id]
    have dlo : U.card*6 ≤ ∑ a ∈ U, G.degree a := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := U) (fun a _ => minimum a)
    change 26+(∑ a ∈ U, G.degree a) ≤ e+2*(∑ a ∈ U, x a) at h
    rw [cross] at h
    omega
  have nearSize (a : V) : (Y.filter (G.Adj a)).card ≤ 2 := by
    apply independentSize _ (filter_subset ..)
    intro b hb c hc adj
    exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,adj⟩)
  have nearBound {U : Finset V} (sub : U ⊆ Y) (a : V) : (U.filter (G.Adj a)).card ≤ 2 :=
    (card_le_card (filter_subset_filter _ sub)).trans (nearSize a)
  have one (a : V) (ha : a ∈ Q) : H+G.degree a ≤ 67 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    have sw := single a haR
    omega
  have two (a : V) (ha : a ∈ Y) : H+G.degree a ≤ 69 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    have sw := single a haR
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
  have scoreY (d : ℕ) (cap : ∀ a ∈ P, G.degree a-2 ≤ d) : scoreTwo ≤ P.card*d+4*B.card := by
    have whole := sum_filter_add_sum_filter_not Y (fun a => 7 ≤ G.degree a)
      (fun a => G.degree a-2)
    change (∑ a ∈ P, (G.degree a-2))+(∑ a ∈ B, (G.degree a-2)) = scoreTwo at whole
    have up := sum_le_sum (s := P) cap
    have low : (∑ a ∈ B, (G.degree a-2)) = B.card*4 := by
      rw [sum_congr rfl fun a ha => by rw [(bMem ha).2.2],sum_const,nsmul_eq_mul,Nat.cast_id]
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at up
    omega
  have genericScore := scoreY 7 (fun a _ => by have := maximum a; omega)
  have qZero (h : 62 ≤ H) : scoreOne = 0 := by
    have q := qBound 0 (fun a ha => by have := one a ha; have := minimum a; omega)
    omega
  have pAdj {a b : V} (ha : a ∈ P) (hb : b ∈ P) (ne : a ≠ b) : G.Adj a b := by
    obtain ⟨haR,xa,da⟩ := pMem ha
    obtain ⟨hbR,xb,db⟩ := pMem hb
    exact shortAdj haR hbR ne (by omega)
  have pTwo := cliqueSize P (fun _ ha _ hb ne => pAdj ha hb ne)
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
  have bFive : B.card ≤ 5 := by
    by_contra! more
    obtain ⟨U,sub,size,free⟩ := Erdos23Dense.independent_triple G tf B (by omega)
    have two := independentSize U (sub.trans bSub) free
    omega
  have bTwo (h : 62 ≤ H) : B.card ≤ 2 := by
    apply cliqueSize
    intro a ha b hb ne
    obtain ⟨haR,xa,da⟩ := bMem ha
    obtain ⟨hbR,xb,db⟩ := bMem hb
    exact shortAdj haR hbR ne (by omega)
  have bNear (a : V) (all : ∀ b ∈ B, G.Adj a b) : B.card ≤ 2 := by
    have sub : B ⊆ Y.filter (G.Adj a) := fun b hb => mem_filter.mpr ⟨bSub hb,all b hb⟩
    exact (card_le_card sub).trans (nearSize a)
  rcases (show H = 60 ∨ H = 61 ∨ H = 62 ∨ H = 63 ∨ 64 ≤ H by omega)
    with h | h | h | h | h
  · by_cases qEmpty : Q.card = 0
    · have qscore := qBound 9 (fun a _ => maximum a)
      by_cases high : ∃ a ∈ P, 8 ≤ G.degree a
      · obtain ⟨a,ha,da⟩ := high
        have low := bNear a (fun b hb => by
          obtain ⟨haR,xa,_⟩ := pMem ha
          obtain ⟨hbR,xb,db⟩ := bMem hb
          have ne : a ≠ b := fun eq => by subst b; omega
          exact shortAdj haR hbR ne (by omega))
        omega
      · have light := scoreY 5 (fun a ha => by
          by_contra! tooLarge
          exact high ⟨a,ha,by omega⟩)
        have pPos : 0 < P.card := by omega
        have farAdj {a b c : V} (ha : a ∈ P) (hb : b ∈ B) (hc : c ∈ B)
            (bc : b ≠ c) (notAB : ¬ G.Adj a b) (notAC : ¬ G.Adj a c) : G.Adj b c := by
          obtain ⟨haR,xa,da⟩ := pMem ha
          obtain ⟨hbR,xb,db⟩ := bMem hb
          obtain ⟨hcR,xc,dc⟩ := bMem hc
          have ab : a ≠ b := fun eq => by subst b; omega
          have ac : a ≠ c := fun eq => by subst c; omega
          by_contra no
          have inT : ({a,b,c} : Finset V) ⊆ T := insert_subset (mem_of_mem_erase haR)
            (insert_subset (mem_of_mem_erase hbR) (singleton_subset_iff.mpr (mem_of_mem_erase hcR)))
          have haNot : a ∉ ({b,c} : Finset V) := by simp [ab,ac]
          have hbNot : b ∉ ({c} : Finset V) := by simp [bc]
          have sw := cross_switch_mass_bound G S {a,b,c} ind bad inT
          simp only [sum_insert haNot,sum_insert hbNot,sum_singleton] at sw
          change 26+(G.degree a+(G.degree b+G.degree c)) ≤
            e+2*(x a+(x b+x c))+mass G {a,b,c} at sw
          have massZero : mass G {a,b,c} = 0 := by
            rw [mass_triple_edges G ab ac bc]
            simp [w,notAB,notAC,no]
          omega
        have far (a : V) (ha : a ∈ P) : (B.filter (fun b => ¬ G.Adj a b)).card ≤ 2 := by
          apply cliqueSize
          intro b hb c hc ne
          exact farAdj ha (mem_filter.mp hb).1 (mem_filter.mp hc).1 ne (mem_filter.mp hb).2 (mem_filter.mp hc).2
        have split (a : V) :
            (B.filter (G.Adj a)).card+(B.filter (fun b => ¬ G.Adj a b)).card = B.card :=
          card_filter_add_card_filter_not (s := B) (G.Adj a)
        obtain ⟨a,ha⟩ := card_pos.mp pPos
        have ba := far a ha
        have xa := nearBound bSub a
        have parts := split a
        have sizeP : P.card = 2 := by omega
        have sizeN : 1 < (B.filter (G.Adj a)).card := by omega
        have notSingleton : ∃ b ∈ P, b ≠ a := by
          by_contra! no
          have sub : P ⊆ {a} := fun b hb => mem_singleton.mpr (no b hb)
          have count := card_le_card sub
          simp at count
          omega
        obtain ⟨b,hb,ne⟩ := notSingleton
        have ab := pAdj ha hb (fun eq => ne eq.symm)
        obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp sizeN
        obtain ⟨hcB,ac⟩ := mem_filter.mp hc
        obtain ⟨hdB,ad⟩ := mem_filter.mp hd
        have notBC : ¬ G.Adj b c := fun adj => tf {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,ac,adj⟩)
        have notBD : ¬ G.Adj b d := fun adj => tf {a,b,d} (is3Clique_triple_iff.mpr ⟨ab,ad,adj⟩)
        exact tf {a,c,d} (is3Clique_triple_iff.mpr ⟨ac,ad,farAdj hb hcB hdB cd notBC notBD⟩)
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero qEmpty)
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      have bound := qBound 7 (fun a ha => by have := one a ha; omega)
      by_cases ordinary : 7 ≤ G.degree a
      · have pEmpty : P.card = 0 := by
          by_contra no
          obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
          obtain ⟨hbR,xb,db⟩ := pMem hb
          have ne : a ≠ b := fun eq => by subst b; omega
          have sw := switchPair haR hbR ne
          omega
        have low := bNear a (fun b hb => by
          obtain ⟨hbR,xb,db⟩ := bMem hb
          have ne : a ≠ b := fun eq => by subst b; omega
          exact shortAdj haR hbR ne (by omega))
        omega
      · have degA : G.degree a = 6 := by have := minimum a; omega
        have qscore := qBound 6 fun b hb => by
          have qEq : b = a := by
            by_contra ne
            have many := Finset.one_lt_card.mpr ⟨a,ha,b,hb,fun eq => ne eq.symm⟩
            omega
          rw [qEq,degA]
        have ymax (b : V) (hb : b ∈ Y) : G.degree b ≤ 7 := by
          obtain ⟨hbR,xb⟩ := mem_filter.mp hb
          have ne : a ≠ b := fun eq => by subst b; omega
          have sw := switchPair haR hbR ne
          omega
        have ysmall : Y.card ≤ 2 := by
          have sub : Y ⊆ Y.filter (G.Adj a) := by
            intro b hb
            obtain ⟨hbR,xb⟩ := mem_filter.mp hb
            have ne : a ≠ b := fun eq => by subst b; omega
            have := minimum b
            exact mem_filter.mpr ⟨hb,shortAdj haR hbR ne (by omega)⟩
          exact (card_le_card sub).trans (nearSize a)
        have yscore := scoreY 5 (fun b hb => by have := ymax b (mem_filter.mp hb).1; omega)
        omega
  · have qscore := qBound 6 (fun a ha => by have := one a ha; omega)
    by_cases qEmpty : Q.card = 0
    · by_cases pEmpty : P.card = 0
      · omega
      · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero pEmpty)
        obtain ⟨haR,xa,da⟩ := pMem ha
        have toLow (b : V) (hb : b ∈ B) : G.Adj a b := by
          obtain ⟨hbR,xb,db⟩ := bMem hb
          exact shortAdj haR hbR (fun eq => by subst b; omega) (by omega)
        have nearby := bNear a toLow
        by_cases pSmall : P.card ≤ 1
        · omega
        · have pos : 0 < (P.erase a).card := by
            rw [card_erase_of_mem ha]
            omega
          obtain ⟨b,hb⟩ := card_pos.mp pos
          obtain ⟨ne,hbP⟩ := mem_erase.mp hb
          obtain ⟨hbR,xb,db⟩ := pMem hbP
          have ab := pAdj ha hbP (fun eq => ne eq.symm)
          have bEmpty : B.card = 0 := by
            by_contra no
            obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
            obtain ⟨hcR,xc,dc⟩ := bMem hc
            have bc := shortAdj hbR hcR (fun eq => by subst c; omega) (by omega)
            exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨ab,toLow c hc,bc⟩)
          omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero qEmpty)
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      have da : G.degree a = 6 := by have := one a ha; have := minimum a; omega
      have pEmpty : P.card = 0 := by
        by_contra no
        obtain ⟨b,hb⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
        obtain ⟨hbR,xb,db⟩ := pMem hb
        have sw := switchPair haR hbR (fun eq => by subst b; omega)
        omega
      have nearby := bNear a (fun b hb => by
        obtain ⟨hbR,xb,db⟩ := bMem hb
        exact shortAdj haR hbR (fun eq => by subst b; omega) (by omega))
      omega
  · have zero := qZero (by omega)
    have := pOne (by omega)
    have := bTwo (by omega)
    omega
  · have zero := qZero (by omega)
    have := pZero (by omega)
    have := bTwo (by omega)
    omega
  · have zero := qZero (by omega)
    have := pZero (by omega)
    have bEmpty : B.card = 0 := by
      by_contra no
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
      have bound := two a (mem_filter.mp ha).1
      have low := (bMem ha).2.2
      omega
    omega

theorem degree_eight_neighbor_mass_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) (dv : G.degree v = 8) : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 59 :=
  degree_seven_or_eight_neighbor_mass_91 G tf m bad minimum maximum v (Or.inr dv)

theorem neighbor_degree_mass_le_degree_add_52_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (v : V) : (∑ a ∈ G.neighborFinset v, G.degree a) ≤ G.degree v+52 := by
  have := minimum v
  have := maximum v
  rcases (show G.degree v = 6 ∨ G.degree v = 7 ∨ G.degree v = 8 ∨ G.degree v = 9 by omega)
    with d | d | d | d
  · have bound := sum_le_sum (s := G.neighborFinset v) fun a _ => maximum a
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,G.card_neighborFinset_eq_degree,d] at bound
    omega
  · have := degree_seven_or_eight_neighbor_mass_91 G tf m bad minimum maximum v (Or.inl d)
    omega
  · have := degree_eight_neighbor_mass_91 G tf m bad minimum maximum v d
    omega
  · have mass := degree_nine_neighbor_mass_91 G tf m bad minimum maximum v d
    have bound := mass.1
    omega

end N5Reduction
