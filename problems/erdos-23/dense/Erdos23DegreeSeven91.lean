import IndependentCoreClipped
import IndependentCoreRectangles

/-! At 91 edges, minimum degree seven rules out a bad cut obstruction with a vertex of degree nine. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

theorem independentCore_cross_switch_bound (G : SimpleGraph V) (S A : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (indA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (inside : A ⊆ Sᶜ) (bad : ∀ c, 52 ≤ loss G c univ) :
    26+(∑ x ∈ A, G.degree x) ≤
      (G.induce (Sᶜ : Finset V)).edgeFinset.card+2*(∑ x ∈ A, degreeOn G S x) := by
  have split : (∑ x ∈ A, degreeOn G S x)+(∑ x ∈ A, degreeOn G Sᶜ x) =
      ∑ x ∈ A, G.degree x := by
    rw [← sum_add_distrib]
    exact sum_congr rfl fun x _ => degreeOn_parts G S x
  have bound := independentCore_switch_bound G S A ind indA inside bad
  omega

theorem cross_switch_mass_bound (G : SimpleGraph V) (S A : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (bad : ∀ c, 52 ≤ loss G c univ)
    (sub : A ⊆ Sᶜ) :
    26+(∑ x ∈ A, G.degree x) ≤ (G.induce (Sᶜ : Finset V)).edgeFinset.card+
      2*(∑ x ∈ A, degreeOn G S x)+mass G A := by
  have dis : Disjoint S A := disjoint_compl_right.mono_right sub
  have point := Erdos23Dense.cut_switch G S A ind dis
  have cuts := bad (Erdos23Dense.side (S ∪ A))
  have equal := core_edges_and_degrees G S ind
  omega

theorem cross_pair_switch_bound (G : SimpleGraph V) (S : Finset V)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) (bad : ∀ c, 52 ≤ loss G c univ)
    {a b : V} (ha : a ∈ Sᶜ) (hb : b ∈ Sᶜ) (ne : a ≠ b) :
    26+G.degree a+G.degree b ≤ (G.induce (Sᶜ : Finset V)).edgeFinset.card+
      2*(degreeOn G S a+degreeOn G S b)+2 := by
  have sub : ({a,b} : Finset V) ⊆ Sᶜ := insert_subset ha (singleton_subset_iff.mpr hb)
  have none : a ∉ ({b} : Finset V) := notMem_singleton.mpr ne
  have weight : mass G {a,b} ≤ 2 := by
    change (∑ x ∈ ({a,b} : Finset V), ∑ y ∈ ({a,b} : Finset V), w G x y) ≤ 2
    simp only [sum_insert none,sum_singleton]
    by_cases edge : G.Adj a b <;> simp [w,edge,G.adj_comm b a]
  have point := cross_switch_mass_bound G S {a,b} ind bad sub
  rw [sum_insert none,sum_singleton,sum_insert none,sum_singleton] at point
  omega

theorem mass_triple_edges (G : SimpleGraph V) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    mass G {a,b,c} = 2*(w G a b+w G a c+w G b c) := by
  have aNot : a ∉ ({b,c} : Finset V) := by simp [ab,ac]
  have bNot : b ∉ ({c} : Finset V) := by simp [bc]
  change (∑ x ∈ ({a,b,c} : Finset V), ∑ y ∈ ({a,b,c} : Finset V), w G x y) = _
  simp only [sum_insert aNot,sum_insert bNot,sum_singleton]
  have ws (x y : V) : w G x y = w G y x := by simp [w,G.adj_comm x y]
  have zero (x : V) : w G x x = 0 := by simp [w]
  rw [ws b a,ws c a,ws c b]
  simp only [zero]
  omega

theorem mass_triple_le_four (G : SimpleGraph V) (tf : G.CliqueFree 3) {a b c : V}
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) : mass G {a,b,c} ≤ 4 := by
  rw [mass_triple_edges G ab ac bc]
  by_cases x : G.Adj a b <;> by_cases y : G.Adj a c <;> by_cases z : G.Adj b c
  · exact False.elim (tf {a,b,c} (is3Clique_triple_iff.mpr ⟨x,y,z⟩))
  all_goals simp [w,x,y,z]

theorem independent_pair_of_nonadjacent (G : SimpleGraph V) {a b : V} (no : ¬ G.Adj a b) :
    ∀ i ∈ ({a,b} : Finset V), ∀ j ∈ ({a,b} : Finset V), ¬ G.Adj i j := by
  intro i hi j hj
  simp only [mem_insert,mem_singleton] at hi hj
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact G.irrefl
  · exact no
  · exact fun h => no h.symm
  · exact G.irrefl

private theorem independent_pair_of_three (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (Q : Finset V) (n : 3 ≤ Q.card) :
    ∃ A ⊆ Q, A.card = 2 ∧ ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
  by_contra! impossible
  obtain ⟨R,hR,rCard⟩ := exists_subset_card_eq n
  apply tf R
  refine ⟨?_,rCard⟩
  intro x hx y hy ne
  change x ∈ R at hx
  change y ∈ R at hy
  by_contra no
  have sub : {x,y} ⊆ Q := insert_subset (hR hx) (singleton_subset_iff.mpr (hR hy))
  have size : ({x,y} : Finset V).card = 2 := by simp [ne]
  obtain ⟨a,ha,b,hb,edge⟩ := impossible {x,y} sub size
  simp only [mem_insert,mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
  · exact G.irrefl edge
  · exact no edge
  · exact no edge.symm
  · exact G.irrefl edge

theorem degree_nine_impossible_of_minimum_seven_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91)
    (minimum : ∀ x, 7 ≤ G.degree x) (bad : ∀ c, 52 ≤ loss G c univ)
    (v : V) (d : G.degree v = 9) : False := by
  let S := G.neighborFinset v
  let R := (Sᶜ : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = 9 := (G.card_neighborFinset_eq_degree v).trans d
  have vIn : v ∈ (Sᶜ : Finset V) := by
    simp [S]
  have rCard : R.card = 15 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vIn,card_compl,sCard]
    decide
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have Hlo : 63 ≤ H := by
    have h := sum_le_sum (s := S) fun a _ => minimum a
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sCard] at h
    change 63 ≤ ∑ a ∈ S, G.degree a
    omega
  have elo : 26 ≤ e := by
    have h := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simpa [e] using h
  have ex : 26 ≤ e ∧ e ≤ 28 := by omega
  have rIn {a : V} (ha : a ∈ R) : a ∈ (Sᶜ : Finset V) := mem_of_mem_erase ha
  have x3 (a : V) (ha : a ∈ R) : 3 ≤ x a := by
    have h := independentCore_cross_switch_bound G S {a} ind
      (by simp) (singleton_subset_iff.mpr (rIn ha)) bad
    simp only [sum_singleton] at h
    change 26+G.degree a ≤ e+2*x a at h
    have := minimum a
    omega
  have vx : x v = 9 := by
    change degreeOn G S v = 9
    rw [← coreProfile_card_eq_degreeOn]
    have same : coreProfile G S v = S := by
      ext a
      simp [coreProfile,S]
    rw [same,sCard]
  have xsum : (∑ a ∈ R, x a)+9=H := by
    have h := sum_erase_add (s := (Sᶜ : Finset V)) x vIn
    rw [vx,complementary_degree_sum G S ind] at h
    exact h
  let Q := R.filter (fun a => x a = 3)
  have qCard : 69 ≤ H+Q.card := by
    have point (a : V) (ha : a ∈ R) : 4 ≤ x a + (if x a = 3 then 1 else 0) := by
      have low := x3 a ha
      split <;> omega
    have h := sum_le_sum point
    simp only [sum_const,nsmul_eq_mul,rCard,sum_add_distrib,← card_filter] at h
    change 15*4 ≤ (∑ a ∈ R, x a)+Q.card at h
    omega
  have noSet (A : Finset V) (sub : A ⊆ Q)
      (indA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) : A.card+26 ≤ e := by
    have inside : A ⊆ (Sᶜ : Finset V) := fun _ ha => rIn (mem_filter.mp (sub ha)).1
    have lower := independentCore_cross_switch_bound G S A ind indA inside bad
    have exactX : (∑ a ∈ A, x a) = A.card*3 := by
      rw [sum_congr rfl fun a ha => (mem_filter.mp (sub ha)).2,sum_const,nsmul_eq_mul,Nat.cast_id]
    have degreeLower : A.card*7 ≤ ∑ a ∈ A, G.degree a := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := A) (fun a _ => minimum a)
    change 26+(∑ a ∈ A, G.degree a) ≤ e+2*(∑ a ∈ A, x a) at lower
    omega
  rcases (show e = 26 ∨ e = 27 ∨ e = 28 by omega) with he | he | he
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    have h := noSet {a} (singleton_subset_iff.mpr ha) (by simp)
    simp at h
    omega
  · obtain ⟨A,hA,cardA,iA⟩ := independent_pair_of_three G tf Q (by omega)
    have h := noSet A hA iA
    omega
  · obtain ⟨A,hA,cardA,iA⟩ := Erdos23Dense.independent_triple G tf Q (by omega)
    have h := noSet A hA iA
    omega

private theorem clipped_91_tangent (d x : ℕ) (dlo : 7 ≤ d) (dhi : d ≤ 8) (xlo : 3 ≤ x) :
    d+17+3*(if d = 8 ∧ x = 4 then 1 else 0) ≤ x*(d+2-2*x)+5*x := by
  rcases (show x = 3 ∨ x = 4 ∨ 5 ≤ x by omega) with rfl | rfl | h
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rw [if_neg (by omega)]
    omega

set_option maxHeartbeats 600000 in
theorem independent_nine_impossible_of_degree_seven_eight_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91)
    (minimum : ∀ x, 7 ≤ G.degree x) (maximum : ∀ x, G.degree x ≤ 8)
    (bad : ∀ c, 52 ≤ loss G c univ) (S : Finset V) (sCard : S.card = 9)
    (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : False := by
  let T := Sᶜ
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let Q := T.filter (fun a => x a = 3)
  let P := T.filter (fun a => 5 ≤ x a)
  let C := T.filter (fun a => G.degree a = 8)
  let Z := T.filter (fun a => G.degree a = 8 ∧ x a = 3)
  let M := T.filter (fun a => G.degree a = 8 ∧ x a = 4)
  have tCard : T.card = 16 := by
    rw [show T = Sᶜ from rfl,card_compl,sCard]
    decide
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have hLo : 63 ≤ H := by
    have low := sum_le_sum (s := S) fun a _ => minimum a
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,sCard] at low
    change 63 ≤ ∑ a ∈ S, G.degree a
    omega
  have eLo : 26 ≤ e := by
    have h := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simpa [e,T] using h
  have xTotal : ∑ a ∈ T, x a = H := complementary_degree_sum G S ind
  have dTotal : H+(∑ a ∈ T, G.degree a) = 182 := by
    change (∑ a ∈ S, G.degree a)+(∑ a ∈ Sᶜ, G.degree a) = 182
    rw [sum_add_sum_compl,G.sum_degrees_eq_twice_card_edges,m]
  have x3 (a : V) (ha : a ∈ T) : 3 ≤ x a := by
    have h := independentCore_cross_switch_bound G S {a} ind
      (by simp) (singleton_subset_iff.mpr ha) bad
    simp only [sum_singleton] at h
    change 26+G.degree a ≤ e+2*x a at h
    have := minimum a
    omega
  have heavyCard : 112+C.card = ∑ a ∈ T, G.degree a := by
    have point (a : V) : 7+(if G.degree a = 8 then 1 else 0) = G.degree a := by
      have := minimum a
      have := maximum a
      split <;> omega
    have h := sum_congr (s₁ := T) rfl (fun a _ => point a)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,tCard,← card_filter] at h
    exact h
  have tangent : 3*M.card+2*H ≤ 131 := by
    have point (a : V) (ha : a ∈ T) :
        G.degree a+17+3*(if G.degree a = 8 ∧ x a = 4 then 1 else 0) ≤
          x a*coreMixedGain G S a+5*x a := by
      have split := degreeOn_parts G S a
      have eq : coreMixedGain G S a = G.degree a+2-2*x a := by
        change degreeOn G T a+2-x a = G.degree a+2-2*x a
        change x a+degreeOn G T a = G.degree a at split
        omega
      rw [eq]
      exact clipped_91_tangent _ _ (minimum a) (maximum a) (x3 a ha)
    have h := sum_le_sum (s := T) point
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,tCard,← mul_sum,← card_filter] at h
    change (∑ a ∈ T, G.degree a)+16*17+3*M.card ≤
      (∑ a ∈ T, x a*coreMixedGain G S a)+5*(∑ a ∈ T, x a) at h
    rw [xTotal] at h
    have clipped := core_clipped_sum G S tf ind bad
    rw [sCard] at clipped
    change 26*9+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ 9*e+H at clipped
    omega
  have pCard : 64+P.card ≤ H+Q.card := by
    have point (a : V) (ha : a ∈ T) :
        4+(if 5 ≤ x a then 1 else 0) ≤ x a+(if x a = 3 then 1 else 0) := by
      have := x3 a ha
      split <;> split <;> omega
    have h := sum_le_sum (s := T) point
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,tCard,← card_filter] at h
    change 16*4+P.card ≤ (∑ a ∈ T, x a)+Q.card at h
    rwa [xTotal] at h
  have covered : C.card ≤ Z.card+M.card+P.card := by
    have sub : C ⊆ (Z ∪ M) ∪ P := by
      intro a ha
      obtain ⟨haT,high⟩ := mem_filter.mp ha
      have := x3 a haT
      rcases (show x a = 3 ∨ x a = 4 ∨ 5 ≤ x a by omega) with h | h | h
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨haT,high,h⟩))
      · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨haT,high,h⟩))
      · exact mem_union_right _ (mem_filter.mpr ⟨haT,h⟩)
    exact (card_le_card sub).trans ((card_union_le (Z ∪ M) P).trans
      (Nat.add_le_add_right (card_union_le Z M) P.card))
  have noSet (A : Finset V) (sub : A ⊆ Q)
      (indA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) : A.card+26 ≤ e := by
    have inside : A ⊆ T := sub.trans (filter_subset ..)
    have lower := independentCore_cross_switch_bound G S A ind indA inside bad
    have exactX : (∑ a ∈ A, x a) = A.card*3 := by
      rw [sum_congr rfl fun a ha => (mem_filter.mp (sub ha)).2,sum_const,nsmul_eq_mul,Nat.cast_id]
    have degreeLower : A.card*7 ≤ ∑ a ∈ A, G.degree a := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := A) (fun a _ => minimum a)
    change 26+(∑ a ∈ A, G.degree a) ≤ e+2*(∑ a ∈ A, x a) at lower
    omega
  have qMax : Q.card ≤ 5 := by
    by_contra! h
    obtain ⟨A,hA,cA,indA⟩ := Erdos23Dense.independent_triple G tf Q (by omega)
    have bound := noSet A hA indA
    omega
  have zSub : Z ⊆ Q := fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
  have zCard := card_le_card zSub
  have smallZ (small : e ≤ 27) : Z.card = 0 := by
    by_contra! h
    obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
    obtain ⟨haT,hd,hx⟩ := mem_filter.mp ha
    have sw := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr haT) bad
    simp only [sum_singleton,hd] at sw
    change 26+8 ≤ e+2*x a at sw
    omega
  rcases (show e = 26 ∨ e = 27 ∨ e = 28 by omega) with he | he | he
  · have empty : Q.card = 0 := by
      by_contra! h
      obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
      have sw := noSet {a} (singleton_subset_iff.mpr ha) (by simp)
      simp at sw
      omega
    have zero := smallZ (by omega)
    omega
  · have few : Q.card ≤ 2 := by
      by_contra! h
      obtain ⟨A,hA,cA,indA⟩ := independent_pair_of_three G tf Q (by omega)
      have sw := noSet A hA indA
      omega
    have zero := smallZ (by omega)
    omega
  · by_cases zero : Z.card = 0
    · omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      obtain ⟨haT,hd,hx⟩ := mem_filter.mp ha
      have aQ : a ∈ Q := zSub ha
      have allAdj (b : V) (hb : b ∈ Q.erase a) : G.Adj a b := by
        obtain ⟨ne,hbQ⟩ := mem_erase.mp hb
        obtain ⟨hbT,hxb⟩ := mem_filter.mp hbQ
        by_contra no
        have inT : {a,b} ⊆ T := insert_subset haT (singleton_subset_iff.mpr hbT)
        have free := independent_pair_of_nonadjacent G no
        have sw := independentCore_cross_switch_bound G S {a,b} ind free inT bad
        rw [sum_insert (by simpa using ne.symm),sum_singleton,
          sum_insert (by simpa using ne.symm),sum_singleton,hd] at sw
        change 26+(8+G.degree b) ≤ e+2*(x a+x b) at sw
        have := minimum b
        omega
      have independent (b : V) (hb : b ∈ Q.erase a) (c : V) (hc : c ∈ Q.erase a) :
          ¬ G.Adj b c := by
        intro adj
        exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨allAdj b hb,allAdj c hc,adj⟩)
      have other := noSet (Q.erase a) (erase_subset _ _) independent
      rw [card_erase_of_mem aQ] at other
      omega

theorem clipped_low_tangent (d x : ℕ) (dlo : 7 ≤ d) (dhi : d ≤ 8) (xlo : 1 ≤ x) :
    d+17+2*(if d = 8 ∧ 3 ≤ x ∧ x ≠ 5 then 1 else 0) ≤
      x*(d+2-2*x)+5*x+12*(if x = 1 then 1 else 0)+4*(if x = 2 then 1 else 0) := by
  rcases (show x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5 ∨ 6 ≤ x by omega)
    with rfl | rfl | rfl | rfl | rfl | h
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · rcases (show d = 7 ∨ d = 8 by omega) with rfl | rfl <;> decide
  · split <;> omega

set_option maxHeartbeats 1000000 in
theorem degree_eight_neighbors_eq_zero_of_minimum_seven_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91)
    (minimum : ∀ x, 7 ≤ G.degree x) (maximum : ∀ x, G.degree x ≤ 8)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 8) :
    ((G.neighborFinset v).filter (fun a => G.degree a = 8)).card = 0 := by
  let S := G.neighborFinset v
  let T := Sᶜ
  let R := (T : Finset V).erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let Q₁ := R.filter (fun a => x a = 1)
  let Q₂ := R.filter (fun a => x a = 2)
  let J := R.filter (fun a => G.degree a = 8 ∧ 3 ≤ x a ∧ x a ≠ 5)
  let C := R.filter (fun a => G.degree a = 8)
  let C₂ := R.filter (fun a => G.degree a = 8 ∧ x a = 2)
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have sCard : S.card = 8 := (G.card_neighborFinset_eq_degree v).trans dv
  have vT : v ∈ T := by simp [T,S]
  have rCard : R.card = 16 := by
    rw [show R = (Sᶜ : Finset V).erase v from rfl,card_erase_of_mem vT,card_compl,sCard]
    decide
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  by_contra! many
  have hLo : 57 ≤ H := by
    have point (a : V) : 7+(if G.degree a = 8 then 1 else 0) = G.degree a := by
      have := minimum a
      have := maximum a
      split <;> omega
    have h := sum_congr (s₁ := S) rfl (fun a _ => point a)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,sCard,← card_filter] at h
    change 8*7+((G.neighborFinset v).filter (fun a => G.degree a = 8)).card = H at h
    omega
  have eHi : e ≤ 34 := by omega
  have vx : x v = 8 := by
    change degreeOn G S v = 8
    rw [← coreProfile_card_eq_degreeOn]
    have same : coreProfile G S v = S := by
      ext a
      simp [coreProfile,S]
    rw [same,sCard]
  have xTotal : (∑ a ∈ R, x a)+8 = H := by
    have h := sum_erase_add (s := T) x vT
    rw [vx,complementary_degree_sum G S ind] at h
    exact h
  have dTotal : H+(∑ a ∈ R, G.degree a)+8 = 182 := by
    have h := sum_erase_add (s := T) (fun a => G.degree a) vT
    rw [dv] at h
    change (∑ a ∈ R, G.degree a)+8 = ∑ a ∈ T, G.degree a at h
    have sum : H+(∑ a ∈ T, G.degree a) = 182 := by
      change (∑ a ∈ S, G.degree a)+(∑ a ∈ Sᶜ, G.degree a) = 182
      rw [sum_add_sum_compl,G.sum_degrees_eq_twice_card_edges,m]
    omega
  have xPos (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h => (mem_compl.mp (mem_of_mem_erase ha)) (G.mem_neighborFinset _ _ |>.mpr h)
    obtain ⟨b,hvb,hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have q₁Adj {a b : V} (ha : a ∈ Q₁) (hb : b ∈ Q₁) (ne : a ≠ b) : G.Adj a b := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    obtain ⟨hbR,xb⟩ := mem_filter.mp hb
    by_contra no
    have inT : ({a,b} : Finset V) ⊆ T :=
      insert_subset (mem_of_mem_erase haR) (singleton_subset_iff.mpr (mem_of_mem_erase hbR))
    have sw := independentCore_cross_switch_bound G S {a,b} ind
      (independent_pair_of_nonadjacent G no) inT bad
    rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton] at sw
    change 26+(G.degree a+G.degree b) ≤ e+2*(x a+x b) at sw
    have := minimum a
    have := minimum b
    omega
  have q₁Small : Q₁.card ≤ 2 := by
    by_contra! h
    obtain ⟨A,sub,size⟩ := exists_subset_card_eq (show 3 ≤ Q₁.card by omega)
    exact tf A ⟨fun _ ha _ hb ne => q₁Adj (sub ha) (sub hb) ne,size⟩
  have q₂NoTriple (A : Finset V) (sub : A ⊆ Q₂)
      (indA : ∀ a ∈ A, ∀ b ∈ A, ¬ G.Adj a b) : A.card ≤ 2 := by
    have inside : A ⊆ T := fun _ ha => mem_of_mem_erase (mem_filter.mp (sub ha)).1
    have sw := independentCore_cross_switch_bound G S A ind indA inside bad
    have exactX : (∑ a ∈ A, x a) = A.card*2 := by
      rw [sum_congr rfl fun a ha => (mem_filter.mp (sub ha)).2,sum_const,nsmul_eq_mul,Nat.cast_id]
    have degreeLower : A.card*7 ≤ ∑ a ∈ A, G.degree a := by
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum_le_sum (s := A) (fun a _ => minimum a)
    change 26+(∑ a ∈ A, G.degree a) ≤ e+2*(∑ a ∈ A, x a) at sw
    omega
  have q₂Small : Q₂.card ≤ 5 := by
    by_contra! h
    obtain ⟨A,sub,cardA,indA⟩ := Erdos23Dense.independent_triple G tf Q₂ (by omega)
    have bound := q₂NoTriple A sub indA
    omega
  have q₁PairUpper {a b : V} (ha : a ∈ Q₁) (hb : b ∈ Q₁) (ne : a ≠ b) :
      26+G.degree a+G.degree b ≤ e+6 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    obtain ⟨hbR,xb⟩ := mem_filter.mp hb
    have sw := cross_pair_switch_bound G S ind bad (mem_of_mem_erase haR) (mem_of_mem_erase hbR) ne
    change 26+G.degree a+G.degree b ≤ e+2*(x a+x b)+2 at sw
    omega
  have penalty (eLow : e ≤ 33) : 12*Q₁.card+4*Q₂.card ≤ 20 := by
    have q₁One : Q₁.card ≤ 1 := by
      by_contra! h
      obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp h
      have pair := q₁PairUpper ha hb ne
      have := minimum a
      have := minimum b
      omega
    by_cases zero : Q₁.card = 0
    · omega
    · obtain ⟨a,ha⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      have allAdj (b : V) (hb : b ∈ Q₂) : G.Adj a b := by
        obtain ⟨hbR,xb⟩ := mem_filter.mp hb
        have ne : a ≠ b := fun eq => by subst b; omega
        by_contra no
        have inT : {a,b} ⊆ T :=
          insert_subset (mem_of_mem_erase haR) (singleton_subset_iff.mpr (mem_of_mem_erase hbR))
        have sw := independentCore_cross_switch_bound G S {a,b} ind
          (independent_pair_of_nonadjacent G no) inT bad
        rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton] at sw
        change 26+(G.degree a+G.degree b) ≤ e+2*(x a+x b) at sw
        have := minimum a
        have := minimum b
        omega
      have free (b : V) (hb : b ∈ Q₂) (c : V) (hc : c ∈ Q₂) : ¬ G.Adj b c := by
        intro adj
        exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨allAdj b hb,allAdj c hc,adj⟩)
      have bound := q₂NoTriple Q₂ (Subset.rfl) free
      omega
  have lowerPoint (a : V) (ha : a ∈ R) :
      G.degree a+17+2*(if G.degree a = 8 ∧ 3 ≤ x a ∧ x a ≠ 5 then 1 else 0) ≤
      x a*coreMixedGain G S a+5*x a+12*(if x a = 1 then 1 else 0)+4*(if x a = 2 then 1 else 0) := by
    have split := degreeOn_parts G S a
    have eq : coreMixedGain G S a = G.degree a+2-2*x a := by
      change degreeOn G T a+2-x a = G.degree a+2-2*x a
      change x a+degreeOn G T a = G.degree a at split
      omega
    rw [eq]
    exact clipped_low_tangent _ _ (minimum a) (maximum a) (xPos a ha)
  have lower := sum_le_sum (s := R) lowerPoint
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,rCard,← mul_sum,← card_filter] at lower
  change (∑ a ∈ R, G.degree a)+16*17+2*J.card ≤
    (∑ a ∈ R, x a*coreMixedGain G S a)+5*(∑ a ∈ R, x a)+12*Q₁.card+4*Q₂.card at lower
  have mixedPart : (∑ a ∈ R, x a*coreMixedGain G S a) =
      ∑ a ∈ T, x a*coreMixedGain G S a := by
    have split := degreeOn_parts G S v
    have z : coreMixedGain G S v = 0 := by
      change degreeOn G T v+2-x v = 0
      change x v+degreeOn G T v = G.degree v at split
      omega
    have := sum_erase_add (s := T) (fun a => x a*coreMixedGain G S a) vT
    simpa only [z,mul_zero,add_zero] using this
  rw [mixedPart] at lower
  have clipped := core_clipped_sum G S tf ind bad
  rw [sCard] at clipped
  change 26*8+(∑ a ∈ T, x a*coreMixedGain G S a) ≤ 8*e+H at clipped
  have eExact : e = 34 := by
    by_contra! h
    have p := penalty (by omega)
    omega
  have pLo : 23+2*J.card ≤ 12*Q₁.card+4*Q₂.card := by omega
  have q₁Pos : 0 < Q₁.card := by omega
  have shortAdj {a b : V} (ha : a ∈ R) (hb : b ∈ R) (ne : a ≠ b)
      (gain : e+2*(x a+x b) < 26+G.degree a+G.degree b) : G.Adj a b := by
    by_contra no
    have inside : ({a,b} : Finset V) ⊆ T :=
      insert_subset (mem_of_mem_erase ha) (singleton_subset_iff.mpr (mem_of_mem_erase hb))
    have sw := independentCore_cross_switch_bound G S {a,b} ind
      (independent_pair_of_nonadjacent G no) inside bad
    rw [sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton] at sw
    change 26+(G.degree a+G.degree b) ≤ e+2*(x a+x b) at sw
    omega
  have triple {a b c : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      26+G.degree a+G.degree b+G.degree c ≤
        e+2*(x a+x b+x c)+mass G {a,b,c} := by
    have inT : ({a,b,c} : Finset V) ⊆ T :=
      insert_subset (mem_of_mem_erase ha) (insert_subset (mem_of_mem_erase hb)
        (singleton_subset_iff.mpr (mem_of_mem_erase hc)))
    have aNot : a ∉ ({b,c} : Finset V) := by simp [ab,ac]
    have bNot : b ∉ ({c} : Finset V) := by simp [bc]
    have sw := cross_switch_mass_bound G S {a,b,c} ind bad inT
    simp only [sum_insert aNot,sum_insert bNot,sum_singleton] at sw
    change 26+(G.degree a+(G.degree b+G.degree c)) ≤
      e+2*(x a+(x b+x c))+mass G {a,b,c} at sw
    omega
  have mixedNe {a b : V} (ha : a ∈ Q₁) (hb : b ∈ Q₂) : a ≠ b := by
    have point := (mem_filter.mp ha).2
    have point' := (mem_filter.mp hb).2
    intro h
    subst b
    omega
  have ordinaryOne (a : V) (ha : a ∈ Q₁) : G.degree a = 7 := by
    by_contra badDegree
    have high : G.degree a = 8 := by have := minimum a; have := maximum a; omega
    have subset : Q₁ ⊆ {a} := by
      intro b hb
      apply mem_singleton.mpr
      by_contra ne
      have pair := q₁PairUpper ha hb (fun eq => ne eq.symm)
      have := minimum b
      omega
    have one : Q₁.card ≤ 1 := by simpa using card_le_card subset
    have allAdj (b : V) (hb : b ∈ Q₂) : G.Adj a b := by
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      obtain ⟨hbR,xb⟩ := mem_filter.mp hb
      exact shortAdj haR hbR (mixedNe ha hb) (by have := minimum b; omega)
    have free (b : V) (hb : b ∈ Q₂) (c : V) (hc : c ∈ Q₂) : ¬ G.Adj b c := by
      intro adj
      exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨allAdj b hb,allAdj c hc,adj⟩)
    have two := q₂NoTriple Q₂ (Subset.rfl) free
    omega
  have sBudgets : 12*Q₁.card+4*Q₂.card ≤ 24 ∧
      2*Q₁.card+Q₂.card+2*C₂.card ≤ 7 := by
    rcases (show Q₁.card = 1 ∨ Q₁.card = 2 by omega) with one | two
    · obtain ⟨a,ha⟩ := card_pos.mp q₁Pos
      let N := Q₂.filter (G.Adj a)
      let D := Q₂.filter (fun b => ¬ G.Adj a b)
      have nSmall : N.card ≤ 2 := by
        apply q₂NoTriple N (filter_subset ..)
        intro b hb c hc adj
        exact tf {a,b,c} (is3Clique_triple_iff.mpr
          ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,adj⟩)
      have dSmall : D.card ≤ 1 := by
        by_contra! h
        obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp h
        obtain ⟨hb₂,notAB⟩ := mem_filter.mp hb
        obtain ⟨hc₂,notAC⟩ := mem_filter.mp hc
        obtain ⟨haR,xa⟩ := mem_filter.mp ha
        obtain ⟨hbR,xb⟩ := mem_filter.mp hb₂
        obtain ⟨hcR,xc⟩ := mem_filter.mp hc₂
        have ab := mixedNe ha hb₂
        have ac := mixedNe ha hc₂
        have upper : mass G {a,b,c} ≤ 2 := by
          rw [mass_triple_edges G ab ac bc]
          by_cases edge : G.Adj b c <;> simp [w,notAB,notAC,edge]
        have sw := triple haR hbR hcR ab ac bc
        have := minimum a
        have := minimum b
        have := minimum c
        omega
      have split : N.card+D.card = Q₂.card := card_filter_add_card_filter_not (s := Q₂) (G.Adj a)
      have highSmall : C₂.card ≤ 1 := by
        by_contra! h
        obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp h
        obtain ⟨haR,xa⟩ := mem_filter.mp ha
        obtain ⟨hbR,bHigh,xb⟩ := mem_filter.mp hb
        obtain ⟨hcR,cHigh,xc⟩ := mem_filter.mp hc
        have ab := mixedNe ha (show b ∈ Q₂ from mem_filter.mpr ⟨hbR,xb⟩)
        have ac := mixedNe ha (show c ∈ Q₂ from mem_filter.mpr ⟨hcR,xc⟩)
        have sw := triple haR hbR hcR ab ac bc
        have upper := mass_triple_le_four G tf ab ac bc
        have := minimum a
        omega
      omega
    · have empty : Q₂.card = 0 := by
        by_contra h
        obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < Q₁.card by omega)
        obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero h)
        obtain ⟨haR,xa⟩ := mem_filter.mp ha
        obtain ⟨hbR,xb⟩ := mem_filter.mp hb
        obtain ⟨hcR,xc⟩ := mem_filter.mp hc
        have ac := mixedNe ha hc
        have bc := mixedNe hb hc
        have sw := triple haR hbR hcR ab ac bc
        have upper := mass_triple_le_four G tf ab ac bc
        have := minimum a
        have := minimum b
        have := minimum c
        omega
      have sub : C₂ ⊆ Q₂ := fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,(mem_filter.mp ha).2.2⟩
      have high := card_le_card sub
      omega
  have jZero : J.card = 0 := by omega
  have highCount : C.card = 5 := by
    have point (a : V) : 7+(if G.degree a = 8 then 1 else 0) = G.degree a := by
      have := minimum a
      have := maximum a
      split <;> omega
    have h := sum_congr (s₁ := R) rfl (fun a _ => point a)
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,rCard,← card_filter] at h
    change 16*7+C.card = ∑ a ∈ R, G.degree a at h
    omega
  have xFloor (a : V) (ha : a ∈ R) : 3+2*(if G.degree a = 8 then 1 else 0) ≤
      x a+2*(if x a = 1 then 1 else 0)+(if x a = 2 then 1 else 0)+
        2*(if G.degree a = 8 ∧ x a = 2 then 1 else 0) := by
    have positive := xPos a ha
    by_cases high : G.degree a = 8
    · have noOne : x a ≠ 1 := by
        intro h
        have ordinary := ordinaryOne a (mem_filter.mpr ⟨ha,h⟩)
        omega
      by_cases two : x a = 2
      · simp [high,two]
      · have five : x a = 5 := by
          by_contra no
          have mem : a ∈ J := mem_filter.mpr ⟨ha,high,by omega,no⟩
          have positive := card_pos.mpr ⟨a,mem⟩
          omega
        simp [high,five]
    · simp only [high,false_and,if_false,mul_zero,add_zero]
      split <;> split <;> omega
  have lowerX := sum_le_sum (s := R) xFloor
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,rCard,← mul_sum,← card_filter] at lowerX
  change 16*3+2*C.card ≤ (∑ a ∈ R, x a)+2*Q₁.card+Q₂.card+2*C₂.card at lowerX
  omega

theorem degree_eight_neighbors_le_one_of_minimum_seven_91 (G : SimpleGraph V)
    (tf : G.CliqueFree 3) (m : G.edgeFinset.card = 91)
    (minimum : ∀ x, 7 ≤ G.degree x) (maximum : ∀ x, G.degree x ≤ 8)
    (bad : ∀ c, 52 ≤ loss G c univ)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 8) :
    ((G.neighborFinset v).filter (fun a => G.degree a = 8)).card ≤ 1 := by
  rw [degree_eight_neighbors_eq_zero_of_minimum_seven_91 G tf m minimum maximum bad saturated v dv]
  decide

end N5Reduction
