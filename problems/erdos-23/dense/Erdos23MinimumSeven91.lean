import Erdos23DegreeSeven91

/-! A saturated 25-vertex triangle-free graph with 91 edges and minimum degree seven has a good cut. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem independent_four_of_nine (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (Q : Finset V) (n : 9 ≤ Q.card) :
    ∃ A ⊆ Q, A.card = 4 ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b := by
  by_contra! none
  obtain ⟨R,rQ,rSize⟩ := exists_subset_card_eq n
  have bound (A : Finset V) (sub : A ⊆ R) (free : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) :
      A.card ≤ 3 := by
    by_contra! h
    obtain ⟨B,sub',size⟩ := exists_subset_card_eq (show 4 ≤ A.card by omega)
    obtain ⟨a,ha,b,hb,edge⟩ := none B (sub'.trans (sub.trans rQ)) size
    exact free a (sub' ha) b (sub' hb) edge
  have degree (v : V) (hv : v ∈ R) : degreeOn G R v = 3 := by
    let N := coreProfile G R v
    have hi : N.card ≤ 3 := bound N (filter_subset ..) (coreProfile_independent G tf R v)
    rw [← coreProfile_card_eq_degreeOn]
    by_contra! neq
    have vNot : v ∉ N := by simp [N,coreProfile]
    let D := R \ insert v N
    have nSub : insert v N ⊆ R := insert_subset hv (filter_subset ..)
    have dSize : 6 ≤ D.card := by
      rw [show D = R \ insert v N from rfl,card_sdiff_of_subset nSub,rSize,card_insert_of_notMem vNot]
      change N.card ≠ 3 at neq
      omega
    obtain ⟨A,sub,size,ind⟩ := Erdos23Dense.independent_triple G tf D dSize
    have avoid (x : V) (hx : x ∈ A) : x ≠ v ∧ ¬ G.Adj v x := by
      obtain ⟨hxR,hnot⟩ := mem_sdiff.mp (sub hx)
      refine ⟨fun h => hnot (mem_insert.mpr (Or.inl h)),?_⟩
      exact fun adj => hnot (mem_insert_of_mem (mem_filter.mpr ⟨hxR,adj⟩))
    have newInd (a : V) (ha : a ∈ insert v A) (b : V) (hb : b ∈ insert v A) : ¬ G.Adj a b := by
      rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
      · subst a; subst b; exact G.irrefl
      · subst a; exact (avoid b hb).2
      · subst b; exact fun adj => (avoid a ha).2 adj.symm
      · exact ind a ha b hb
    have newBound := bound (insert v A) (insert_subset hv (sub.trans sdiff_subset)) newInd
    have fresh : v ∉ A := fun h => (avoid v h).1 rfl
    rw [card_insert_of_notMem fresh,size] at newBound
    omega
  have total := induced_degree_sum G R
  rw [sum_congr rfl degree,sum_const,nsmul_eq_mul,Nat.cast_id,rSize] at total
  omega

private theorem no_independent_eight_sum63 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (S : Finset V) (size : S.card = 8) (sum : (∑ a ∈ S, G.degree a) = 63)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (outside : ∀ a ∈ Sᶜ, G.degree a = 7) : False := by
  let T := Sᶜ
  let x := degreeOn G S
  let e := (G.induce (T : Finset V)).edgeFinset.card
  have tCard : T.card = 17 := by rw [show T = Sᶜ from rfl,card_compl,size]; decide
  have core : e = 28 := by
    have h := core_edges_and_degrees G S ind
    rw [sum,m] at h
    change 63+e=91 at h
    omega
  have xSum : (∑ a ∈ T, x a) = 63 := (complementary_degree_sum G S ind).trans sum
  have lowerPoint (a : V) (ha : a ∈ T) : 24 ≤ x a*coreMixedGain G S a+5*x a := by
    have da := outside a ha
    have switch := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr ha) bad
    simp only [sum_singleton,da] at switch
    change 26+7 ≤ e+2*x a at switch
    have split := degreeOn_parts G S a
    have eq : coreMixedGain G S a = 7+2-2*x a := by
      change degreeOn G T a+2-x a = 7+2-2*x a
      change x a+degreeOn G T a = G.degree a at split
      omega
    have hx : 3 ≤ x a := by omega
    have point := clipped_low_tangent 7 (x a) le_rfl (by decide) (by omega)
    simp only [show ¬ 7 = 8 by decide,false_and,if_false,mul_zero,add_zero] at point
    rw [eq]
    have noOne : x a ≠ 1 := by omega
    have noTwo : x a ≠ 2 := by omega
    simpa [noOne,noTwo] using point
  have lower := sum_le_sum (s := T) lowerPoint
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,tCard,← mul_sum,xSum] at lower
  have upper := core_clipped_sum G S tf ind bad
  rw [size,sum] at upper
  change 26*8+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ 8*e+63 at upper
  omega

private theorem mass_four_star (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (ac : G.Adj a c) (ad : G.Adj a d)
    (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (noBC : ¬ G.Adj b c) (noBD : ¬ G.Adj b d) (noCD : ¬ G.Adj c d) :
    mass G {a,b,c,d} = 6 := by
  have aNot : a ∉ ({b,c,d} : Finset V) := by simp [ab.ne,ac.ne,ad.ne]
  have bNot : b ∉ ({c,d} : Finset V) := by simp [bc,bd]
  have cNot : c ∉ ({d} : Finset V) := by simp [cd]
  change (∑ x ∈ ({a,b,c,d} : Finset V), ∑ y ∈ ({a,b,c,d} : Finset V), w G x y) = 6
  simp only [sum_insert aNot,sum_insert bNot,sum_insert cNot,sum_singleton]
  have noCB : ¬ G.Adj c b := fun h => noBC h.symm
  have noDB : ¬ G.Adj d b := fun h => noBD h.symm
  have noDC : ¬ G.Adj d c := fun h => noCD h.symm
  simp [w,ab,ac,ad,ab.symm,ac.symm,ad.symm,noBC,noBD,noCD,noCB,noDB,noDC]

set_option maxHeartbeats 650000 in
private theorem no_dominating_heavy_side (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (S : Finset V) (sSize : S.card = 7) (sum : (∑ a ∈ S, G.degree a) = 56)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (outside : ∀ a ∈ Sᶜ, G.degree a = 7)
    (dominates : ∀ a ∈ Sᶜ, 1 ≤ degreeOn G S a) : False := by
  let T := Sᶜ
  let x := degreeOn G S
  let Q₁ := T.filter (fun a => x a = 1)
  let Q₂ := T.filter (fun a => x a = 2)
  have tSize : T.card = 18 := by rw [show T = Sᶜ from rfl,card_compl,sSize]; decide
  have core : (G.induce (T : Finset V)).edgeFinset.card = 35 := by
    have h := core_edges_and_degrees G S ind
    rw [sum,m] at h
    change 56+(G.induce (T : Finset V)).edgeFinset.card = 91 at h
    omega
  have xSum : (∑ a ∈ T, x a) = 56 := (complementary_degree_sum G S ind).trans sum
  have point (a : V) (ha : a ∈ T) :
      24 ≤ x a*coreMixedGain G S a+5*x a+
        12*(if x a = 1 then 1 else 0)+4*(if x a = 2 then 1 else 0) := by
    have da := outside a ha
    have split := degreeOn_parts G S a
    have eq : coreMixedGain G S a = 7+2-2*x a := by
      change degreeOn G T a+2-x a = 7+2-2*x a
      change x a+degreeOn G T a = G.degree a at split
      omega
    rw [eq]
    have h := clipped_low_tangent 7 (x a) le_rfl (by decide) (dominates a ha)
    simpa using h
  have lower := sum_le_sum (s := T) point
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,tSize,← mul_sum,← card_filter] at lower
  change 18*24 ≤ (∑ a ∈ T, x a*coreMixedGain G S a)+5*(∑ a ∈ T, x a)+12*Q₁.card+4*Q₂.card at lower
  have upper := core_clipped_sum G S tf ind bad
  rw [sSize,sum] at upper
  change 26*7+(∑ a ∈ T, x a*coreMixedGain G S a) ≤
    7*(G.induce (T : Finset V)).edgeFinset.card+56 at upper
  rw [core] at upper
  have penalty : 33 ≤ 12*Q₁.card+4*Q₂.card := by omega
  have q₂Three (A : Finset V) (sub : A ⊆ Q₂)
      (free : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) : A.card ≤ 3 := by
    have into : A ⊆ T := sub.trans (filter_subset ..)
    have h := independentCore_cross_switch_bound G S A ind free into bad
    have exactX : (∑ a ∈ A, x a) = A.card*2 := by
      rw [sum_congr rfl fun a ha => (mem_filter.mp (sub ha)).2,sum_const,nsmul_eq_mul,Nat.cast_id]
    have exactD : (∑ a ∈ A, G.degree a) = A.card*7 := by
      rw [sum_congr rfl fun a ha => outside a (into ha),sum_const,nsmul_eq_mul,Nat.cast_id]
    change 26+(∑ a ∈ A, G.degree a) ≤ (G.induce (T : Finset V)).edgeFinset.card+
      2*(∑ a ∈ A, x a) at h
    rw [core,exactX,exactD] at h
    omega
  have q₂Small : Q₂.card ≤ 8 := by
    by_contra! h
    obtain ⟨A,sub,size,free⟩ := independent_four_of_nine G tf Q₂ (by omega)
    have three := q₂Three A sub free
    omega
  have q₁Adj {a b : V} (ha : a ∈ Q₁) (hb : b ∈ Q₁) (ne : a ≠ b) : G.Adj a b := by
    obtain ⟨haT,xa⟩ := mem_filter.mp ha
    obtain ⟨hbT,xb⟩ := mem_filter.mp hb
    by_contra no
    have inT : ({a,b} : Finset V) ⊆ T := insert_subset haT (singleton_subset_iff.mpr hbT)
    have sw := independentCore_cross_switch_bound G S {a,b} ind
      (independent_pair_of_nonadjacent G no) inT bad
    rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton,
      outside a haT,outside b hbT] at sw
    change 26+(7+7) ≤ (G.induce (T : Finset V)).edgeFinset.card+2*(x a+x b) at sw
    rw [core] at sw
    omega
  have q₁Small : Q₁.card ≤ 2 := by
    by_contra! h
    obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 3 ≤ Q₁.card by omega)
    exact tf A ⟨fun _ ha _ hb ne => q₁Adj (sub ha) (sub hb) ne,size⟩
  have mixedNe {a b : V} (ha : a ∈ Q₁) (hb : b ∈ Q₂) : a ≠ b := by
    have xa := (mem_filter.mp ha).2
    have xb := (mem_filter.mp hb).2
    intro h
    subst b
    omega
  have triple {a b c : V} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : 12 ≤ 2*(x a+x b+x c)+mass G {a,b,c} := by
    have inT : ({a,b,c} : Finset V) ⊆ T :=
      insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
    have aNot : a ∉ ({b,c} : Finset V) := by simp [ab,ac]
    have bNot : b ∉ ({c} : Finset V) := by simp [bc]
    have h := cross_switch_mass_bound G S {a,b,c} ind bad inT
    simp only [sum_insert aNot,sum_insert bNot,sum_singleton,outside a ha,outside b hb,outside c hc] at h
    change 26+(7+(7+7)) ≤ (G.induce (T : Finset V)).edgeFinset.card+
      2*(x a+(x b+x c))+mass G {a,b,c} at h
    rw [core] at h
    omega
  rcases show Q₁.card = 1 ∨ Q₁.card = 2 by omega with one | two
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q₁.card by omega)
    let N := Q₂.filter (G.Adj a)
    let D := Q₂.filter (fun b => ¬ G.Adj a b)
    have near : N.card ≤ 3 := by
      apply q₂Three N (filter_subset ..)
      intro b hb c hc edge
      exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,edge⟩)
    have far : D.card ≤ 2 := by
      by_contra! h
      obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
      apply tf A
      refine ⟨?_,size⟩
      intro b hb c hc bc
      obtain ⟨hb₂,notAB⟩ := mem_filter.mp (sub hb)
      obtain ⟨hc₂,notAC⟩ := mem_filter.mp (sub hc)
      obtain ⟨haT,xa⟩ := mem_filter.mp ha
      obtain ⟨hbT,xb⟩ := mem_filter.mp hb₂
      obtain ⟨hcT,xc⟩ := mem_filter.mp hc₂
      by_contra no
      have ab := mixedNe ha hb₂
      have ac := mixedNe ha hc₂
      have switch := triple haT hbT hcT ab ac bc
      have weight : mass G {a,b,c} = 0 := by rw [mass_triple_edges G ab ac bc]; simp [w,notAB,notAC,no]
      omega
    have split : N.card+D.card = Q₂.card := card_filter_add_card_filter_not (s := Q₂) (G.Adj a)
    omega
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < Q₁.card by omega)
    have edge := q₁Adj ha hb ab
    have covers (c : V) (hc : c ∈ Q₂) : G.Adj a c ∨ G.Adj b c := by
      by_contra! none
      obtain ⟨haT,xa⟩ := mem_filter.mp ha
      obtain ⟨hbT,xb⟩ := mem_filter.mp hb
      obtain ⟨hcT,xc⟩ := mem_filter.mp hc
      have ac := mixedNe ha hc
      have bc := mixedNe hb hc
      have switch := triple haT hbT hcT ab ac bc
      have weight : mass G {a,b,c} = 2 := by
        rw [mass_triple_edges G ab ac bc]
        simp [w,edge,none.1,none.2]
      omega
    have atMostOne {u v : V} (hu : u ∈ Q₁) (hv : v ∈ Q₁) (edge : G.Adj u v) :
        (Q₂.filter (G.Adj u)).card ≤ 1 := by
      by_contra! h
      obtain ⟨c,hc,d,hd,cd⟩ := Finset.one_lt_card.mp h
      obtain ⟨hc₂,uc⟩ := mem_filter.mp hc
      obtain ⟨hd₂,ud⟩ := mem_filter.mp hd
      obtain ⟨huT,xu⟩ := mem_filter.mp hu
      obtain ⟨hvT,xv⟩ := mem_filter.mp hv
      obtain ⟨hcT,xc⟩ := mem_filter.mp hc₂
      obtain ⟨hdT,xd⟩ := mem_filter.mp hd₂
      have vc := mixedNe hv hc₂
      have vd := mixedNe hv hd₂
      have noVC : ¬ G.Adj v c := fun adj => tf {u,v,c} (is3Clique_triple_iff.mpr ⟨edge,uc,adj⟩)
      have noVD : ¬ G.Adj v d := fun adj => tf {u,v,d} (is3Clique_triple_iff.mpr ⟨edge,ud,adj⟩)
      have noCD : ¬ G.Adj c d := fun adj => tf {u,c,d} (is3Clique_triple_iff.mpr ⟨uc,ud,adj⟩)
      have inT : ({u,v,c,d} : Finset V) ⊆ T :=
        insert_subset huT (insert_subset hvT (insert_subset hcT (singleton_subset_iff.mpr hdT)))
      have uNot : u ∉ ({v,c,d} : Finset V) := by simp [edge.ne,uc.ne,ud.ne]
      have vNot : v ∉ ({c,d} : Finset V) := by simp [vc,vd]
      have cNot : c ∉ ({d} : Finset V) := by simp [cd]
      have switch := cross_switch_mass_bound G S {u,v,c,d} ind bad inT
      simp only [sum_insert uNot,sum_insert vNot,sum_insert cNot,sum_singleton,
        outside u huT,outside v hvT,outside c hcT,outside d hdT] at switch
      change 26+(7+(7+(7+7))) ≤ (G.induce (T : Finset V)).edgeFinset.card+
        2*(x u+(x v+(x c+x d)))+mass G {u,v,c,d} at switch
      rw [core] at switch
      have weight := mass_four_star G edge uc ud vc vd cd noVC noVD noCD
      omega
    have sub : Q₂ ⊆ Q₂.filter (G.Adj a) ∪ Q₂.filter (G.Adj b) := by
      intro c hc
      rcases covers c hc with ca | cb
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,ca⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,cb⟩)
    have bound := (card_le_card sub).trans (card_union_le _ _)
    have sizeA := atMostOne ha hb edge
    have sizeB := atMostOne hb ha edge.symm
    omega

theorem minimum_seven_impossible_at_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 7 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y) : False := by
  have cap (a : V) : G.degree a ≤ 8 := by
    by_contra! h
    have nine : G.degree a = 9 := by have := maximum a; omega
    exact degree_nine_impossible_of_minimum_seven_91 G tf m minimum bad a nine
  let S := univ.filter (fun a => G.degree a = 8)
  have outside (a : V) (ha : a ∈ Sᶜ) : G.degree a = 7 := by
    have notEight : G.degree a ≠ 8 := by
      intro h
      exact (mem_compl.mp ha) (mem_filter.mpr ⟨mem_univ _,h⟩)
    have := cap a
    have := minimum a
    omega
  have sCard : S.card = 7 := by
    have point (a : V) : 7+(if G.degree a = 8 then 1 else 0) = G.degree a := by
      have := minimum a
      have := cap a
      split <;> omega
    have h := sum_congr (s₁ := (univ : Finset V)) rfl (fun a _ => point a)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← card_filter] at h
    rw [G.sum_degrees_eq_twice_card_edges,m] at h
    change 25*7+S.card = 2*91 at h
    omega
  have dSum : (∑ a ∈ S, G.degree a) = 56 := by
    rw [sum_congr rfl fun a ha => (mem_filter.mp ha).2,sum_const,nsmul_eq_mul,Nat.cast_id,sCard]
    decide
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    have empty := degree_eight_neighbors_eq_zero_of_minimum_seven_91
      G tf m minimum cap bad saturated a (mem_filter.mp ha).2
    have mem : b ∈ (G.neighborFinset a).filter (fun x => G.degree x = 8) :=
      mem_filter.mpr ⟨(G.mem_neighborFinset a b).mpr edge,(mem_filter.mp hb).2⟩
    have positive := card_pos.mpr ⟨b,mem⟩
    omega
  have dominates (a : V) (ha : a ∈ Sᶜ) : 1 ≤ degreeOn G S a := by
    by_contra! h
    have abs (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
      intro edge
      have point : b ∈ coreProfile G S a := mem_filter.mpr ⟨hb,edge⟩
      have positive := card_pos.mpr ⟨b,point⟩
      rw [coreProfile_card_eq_degreeOn] at positive
      omega
    let A := insert a S
    have newInd (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ A) : ¬ G.Adj x y := by
      rcases mem_insert.mp hx with ex | hx <;> rcases mem_insert.mp hy with ey | hy
      · subst x; subst y; exact G.irrefl
      · subst x; exact abs y hy
      · subst y; exact fun adj => abs x hx adj.symm
      · exact ind x hx y hy
    have newSize : A.card = 8 := by
      rw [show A = insert a S from rfl,card_insert_of_notMem (mem_compl.mp ha),sCard]
    have newSum : (∑ b ∈ A, G.degree b) = 63 := by
      rw [show A = insert a S from rfl,sum_insert (mem_compl.mp ha),outside a ha,dSum]
    have newOut (b : V) (hb : b ∈ Aᶜ) : G.degree b = 7 :=
      outside b (mem_compl.mpr fun h => (mem_compl.mp hb) (mem_insert_of_mem h))
    exact no_independent_eight_sum63 G tf m bad A newSize newSum newInd newOut
  exact no_dominating_heavy_side G tf m bad S sCard dSum ind outside dominates

end N5Reduction
