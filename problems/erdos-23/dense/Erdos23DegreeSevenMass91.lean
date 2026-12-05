import Erdos23DegreeEight91
import Erdos23MinimumSeven91

/-! Sharpen the neighbor-degree mass bound for a degree-seven vertex. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

set_option maxHeartbeats 1200000 in
theorem degree_seven_neighbor_mass_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 7) :
    (∑ a ∈ G.neighborFinset v, G.degree a) ≤ 58 := by
  have previous := degree_seven_or_eight_neighbor_mass_91 G tf m bad minimum maximum v (Or.inl dv)
  by_contra! large
  have h : (∑ a ∈ G.neighborFinset v, G.degree a) = 59 := by omega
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
  change H = 59 at h
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have hEq : H+e=91 := (core_edges_and_degrees G S ind).trans m
  have eLo : 26 ≤ e := by
    have empty := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simpa [e,T] using empty
  have hCore : e = 32 := by omega
  have xPos (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h => (mem_compl.mp (mem_of_mem_erase ha)) (G.mem_neighborFinset _ _ |>.mpr h)
    obtain ⟨b,hvb,hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have norm := neighborhood_tangent_of_positive_profiles_91 G tf m bad minimum maximum v (by omega) xPos
  change 690 ≤ 68*G.degree v+(10-G.degree v)*H+scoreOne+scoreTwo at norm
  rw [dv] at norm
  have budget : 37 ≤ scoreOne+scoreTwo := by omega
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
  have one (a : V) (ha : a ∈ Q) : H+G.degree a ≤ 67 := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    have sw := single a haR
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
  let gain (a : V) := G.degree a-2*x a
  have gainCap (U : Finset V) (sub : U ⊆ Q ∪ Y)
      (free : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) : (∑ a ∈ U, gain a) ≤ 6 := by
    have allowed (a : V) (ha : a ∈ U) : a ∈ R ∧ x a ≤ 2 := by
      rcases mem_union.mp (sub ha) with ha | ha
      · exact ⟨(mem_filter.mp ha).1,by have := (mem_filter.mp ha).2; omega⟩
      · exact ⟨(mem_filter.mp ha).1,by have := (mem_filter.mp ha).2; omega⟩
    have point (a : V) (ha : a ∈ U) : gain a+2*x a = G.degree a := by
      have low := minimum a
      have hi := (allowed a ha).2
      change G.degree a-2*x a+2*x a = G.degree a
      omega
    have total := sum_congr (s₁ := U) rfl point
    simp only [sum_add_distrib,← mul_sum] at total
    have sw := independentCore_cross_switch_bound G S U ind free
      (fun a ha => mem_of_mem_erase (allowed a ha).1) bad
    change 26+(∑ a ∈ U, G.degree a) ≤ e+2*(∑ a ∈ U, x a) at sw
    omega
  have yFree (U : Finset V) (sub : U ⊆ Y) (free : ∀ a ∈ U, ∀ b ∈ U, ¬ G.Adj a b) :
      (∑ a ∈ U, (G.degree a-2)) ≤ 12 := by
    have bound := gainCap U (sub.trans subset_union_right) free
    have point (a : V) (ha : a ∈ U) : G.degree a-2 ≤ 2*gain a := by
      have two := (mem_filter.mp (sub ha)).2
      have low := minimum a
      change G.degree a-2 ≤ 2*(G.degree a-2*x a)
      omega
    have s := sum_le_sum point
    rw [← mul_sum] at s
    omega
  have nearFree (U : Finset V) (a : V) :
      ∀ b ∈ U.filter (G.Adj a), ∀ c ∈ U.filter (G.Adj a), ¬ G.Adj b c := by
    intro b hb c hc adj
    exact tf {a,b,c} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,adj⟩)
  have nearP (a : V) : (P.filter (G.Adj a)).card ≤ 2 := by
    let U := P.filter (G.Adj a)
    change U.card ≤ 2
    have sub : U ⊆ P := filter_subset ..
    have sw := gainCap U (sub.trans ((filter_subset ..).trans subset_union_right)) (nearFree P a)
    have point (b : V) (hb : b ∈ U) : 3 ≤ gain b := by
      obtain ⟨_,xb,db⟩ := pMem (sub hb)
      change 3 ≤ G.degree b-2*x b
      omega
    have sum := sum_le_sum point
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at sum
    omega
  have nearB (a : V) : (B.filter (G.Adj a)).card ≤ 3 := by
    let U := B.filter (G.Adj a)
    change U.card ≤ 3
    have sub : U ⊆ B := filter_subset ..
    have sw := gainCap U (sub.trans (bSub.trans subset_union_right)) (nearFree B a)
    have point (b : V) (hb : b ∈ U) : gain b = 2 := by
      obtain ⟨_,xb,db⟩ := bMem (sub hb)
      change G.degree b-2*x b = 2
      omega
    rw [sum_congr rfl point,sum_const,nsmul_eq_mul,Nat.cast_id] at sw
    omega
  have triple {a b c : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
      26+G.degree a+G.degree b+G.degree c ≤ e+2*(x a+x b+x c)+mass G {a,b,c} := by
    have inT : ({a,b,c} : Finset V) ⊆ T := insert_subset (mem_of_mem_erase ha)
      (insert_subset (mem_of_mem_erase hb) (singleton_subset_iff.mpr (mem_of_mem_erase hc)))
    have aNot : a ∉ ({b,c} : Finset V) := by simp [ab,ac]
    have bNot : b ∉ ({c} : Finset V) := by simp [bc]
    have sw := cross_switch_mass_bound G S {a,b,c} ind bad inT
    simp only [sum_insert aNot,sum_insert bNot,sum_singleton] at sw
    change 26+(G.degree a+(G.degree b+G.degree c)) ≤
      e+2*(x a+(x b+x c))+mass G {a,b,c} at sw
    omega
  have farAdj {a b c : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R)
      (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (notAB : ¬ G.Adj a b) (notAC : ¬ G.Adj a c)
      (profitable : e+2*(x a+x b+x c) < 26+G.degree a+G.degree b+G.degree c) : G.Adj b c := by
    by_contra no
    have gain := triple ha hb hc ab ac bc
    have weight : mass G {a,b,c} = 0 := by
      rw [mass_triple_edges G ab ac bc]
      simp [w,notAB,notAC,no]
    omega
  have qAdj {a b : V} (ha : a ∈ Q) (hb : b ∈ Q) (ne : a ≠ b) : G.Adj a b := by
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    obtain ⟨hbR,xb⟩ := mem_filter.mp hb
    exact shortAdj haR hbR ne (by have := minimum a; have := minimum b; omega)
  have qTwo := cliqueSize Q (fun _ ha _ hb ne => qAdj ha hb ne)
  rcases (show Q.card = 2 ∨ Q.card = 1 ∨ Q.card = 0 by omega) with qSize | qSize | qSize
  · obtain ⟨a,ha,b,hb,ab⟩ := Finset.one_lt_card.mp (show 1 < Q.card by omega)
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    obtain ⟨hbR,xb⟩ := mem_filter.mp hb
    have adjacent := qAdj ha hb ab
    have noHigh (a : V) (ha : a ∈ Q) : G.degree a = 6 := by
      have pos : 0 < (Q.erase a).card := by rw [card_erase_of_mem ha]; omega
      obtain ⟨b,hb⟩ := card_pos.mp pos
      obtain ⟨ne,hbQ⟩ := mem_erase.mp hb
      obtain ⟨haR,xa⟩ := mem_filter.mp ha
      obtain ⟨hbR,xb⟩ := mem_filter.mp hbQ
      have sw := switchPair haR hbR (fun eq => ne eq.symm)
      have := minimum a
      have := minimum b
      omega
    have da := noHigh a ha
    have db := noHigh b hb
    have capQ := qBound 6 fun a ha => (noHigh a ha).le
    have pEmpty : P.card = 0 := by
      by_contra no
      obtain ⟨c,hc⟩ := card_pos.mp (Nat.pos_of_ne_zero no)
      obtain ⟨hcR,xc,dc⟩ := pMem hc
      have ac : a ≠ c := fun eq => by subst c; omega
      have bc : b ≠ c := fun eq => by subst c; omega
      have sw := triple haR hbR hcR ab ac bc
      have upper := mass_triple_le_four G tf ab ac bc
      omega
    have covers (c : V) (hc : c ∈ B) : G.Adj a c ∨ G.Adj b c := by
      by_contra! no
      obtain ⟨hcR,xc,dc⟩ := bMem hc
      have ac : a ≠ c := fun eq => by subst c; omega
      have bc : b ≠ c := fun eq => by subst c; omega
      have sw := triple haR hbR hcR ab ac bc
      have mass : mass G {a,b,c} = 2 := by
        rw [mass_triple_edges G ab ac bc]
        simp [w,adjacent,no.1,no.2]
      omega
    have group (a b : V) (ha : a ∈ Q) (hb : b ∈ Q) (edge : G.Adj a b) :
        (B.filter (G.Adj a)).card ≤ 1 := by
      let U := B.filter (G.Adj a)
      change U.card ≤ 1
      have inY : U ⊆ Y := (filter_subset ..).trans bSub
      have noAdj (c : V) (hc : c ∈ U) : ¬ G.Adj b c := fun adj =>
        tf {a,b,c} (is3Clique_triple_iff.mpr ⟨edge,(mem_filter.mp hc).2,adj⟩)
      have fresh : b ∉ U := fun hc => by
        have one := (mem_filter.mp hb).2
        have two := (mem_filter.mp (inY hc)).2
        omega
      have free (x : V) (hx : x ∈ insert b U) (y : V) (hy : y ∈ insert b U) :
          ¬ G.Adj x y := by
        rcases mem_insert.mp hx with ex | hx <;> rcases mem_insert.mp hy with ey | hy
        · subst x; subst y; exact G.irrefl
        · subst x; exact noAdj y hy
        · subst y; exact fun adj => noAdj x hx adj.symm
        · exact nearFree B a x hx y hy
      have subset : insert b U ⊆ Q∪Y := insert_subset (mem_union_left _ hb)
        (inY.trans subset_union_right)
      have cap := gainCap (insert b U) subset free
      have qWeight : gain b = 4 := by
        have one := (mem_filter.mp hb).2
        have db := noHigh b hb
        change G.degree b-2*x b = 4
        omega
      have point (c : V) (hc : c ∈ U) : gain c = 2 := by
        obtain ⟨_,xc,dc⟩ := bMem (mem_filter.mp hc).1
        change G.degree c-2*x c = 2
        omega
      rw [sum_insert fresh,qWeight,sum_congr rfl point,sum_const,nsmul_eq_mul,Nat.cast_id] at cap
      omega
    have subset : B ⊆ B.filter (G.Adj a) ∪ B.filter (G.Adj b) := by
      intro c hc
      rcases covers c hc with h | h
      · exact mem_union_left _ (mem_filter.mpr ⟨hc,h⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hc,h⟩)
    have count := (card_le_card subset).trans (card_union_le _ _)
    have ca := group a b ha hb adjacent
    have cb := group b a hb ha adjacent.symm
    omega
  · obtain ⟨a,ha⟩ := card_pos.mp (show 0 < Q.card by omega)
    obtain ⟨haR,xa⟩ := mem_filter.mp ha
    let N := Y.filter (G.Adj a)
    let D := Y.filter (fun b => ¬ G.Adj a b)
    have near := yFree N (filter_subset ..) (nearFree Y a)
    have split : (∑ b ∈ N, (G.degree b-2))+(∑ b ∈ D, (G.degree b-2)) = scoreTwo :=
      sum_filter_add_sum_filter_not Y (G.Adj a) (fun b => G.degree b-2)
    have farB : D ⊆ B := by
      intro b hb
      obtain ⟨y,no⟩ := mem_filter.mp hb
      obtain ⟨hbR,xb⟩ := mem_filter.mp y
      refine mem_filter.mpr ⟨y,?_⟩
      intro high
      have ne : a ≠ b := fun h => by subst b; omega
      exact no (shortAdj haR hbR ne (by have := minimum a; omega))
    have farSmall : D.card ≤ 2 := by
      apply cliqueSize
      intro b hb c hc bc
      obtain ⟨hbR,xb,db⟩ := bMem (farB hb)
      obtain ⟨hcR,xc,dc⟩ := bMem (farB hc)
      have ab : a ≠ b := fun h => by subst b; omega
      have ac : a ≠ c := fun h => by subst c; omega
      exact farAdj haR hbR hcR ab ac bc (mem_filter.mp hb).2 (mem_filter.mp hc).2
        (by have := minimum a; omega)
    have farScore : (∑ b ∈ D, (G.degree b-2)) = D.card*4 := by
      rw [sum_congr rfl fun b hb => by rw [(bMem (farB hb)).2.2],sum_const,nsmul_eq_mul,Nat.cast_id]
    have qHi := qBound 8 fun a ha => by have := one a ha; omega
    omega
  · have qHi := qBound 9 (fun a _ => maximum a)
    have pFive : P.card ≤ 5 := by
      by_contra! tooMany
      obtain ⟨U,sub,size,free⟩ := Erdos23Dense.independent_triple G tf P (by omega)
      have sw := gainCap U (sub.trans ((filter_subset ..).trans subset_union_right)) free
      have point (b : V) (hb : b ∈ U) : 3 ≤ gain b := by
        obtain ⟨_,xb,db⟩ := pMem (sub hb)
        change 3 ≤ G.degree b-2*x b
        omega
      have sum := sum_le_sum point
      simp only [sum_const,nsmul_eq_mul,Nat.cast_id,size] at sum
      omega
    have bEight : B.card ≤ 8 := by
      by_contra! tooMany
      obtain ⟨U,sub,size,free⟩ := independent_four_of_nine G tf B (by omega)
      have sw := gainCap U (sub.trans (bSub.trans subset_union_right)) free
      have point (b : V) (hb : b ∈ U) : gain b = 2 := by
        obtain ⟨_,xb,db⟩ := bMem (sub hb)
        change G.degree b-2*x b = 2
        omega
      rw [sum_congr rfl point,sum_const,nsmul_eq_mul,Nat.cast_id,size] at sw
      omega
    have pPos : 0 < P.card := by omega
    have bPos : 0 < B.card := by omega
    have pFar (a : V) (ha : a ∈ B) : (P.filter (fun b => ¬ G.Adj a b)).card ≤ 2 := by
      apply cliqueSize
      intro b hb c hc bc
      obtain ⟨haR,xa,da⟩ := bMem ha
      obtain ⟨hbR,xb,db⟩ := pMem (mem_filter.mp hb).1
      obtain ⟨hcR,xc,dc⟩ := pMem (mem_filter.mp hc).1
      have ab : a ≠ b := fun h => by subst b; omega
      have ac : a ≠ c := fun h => by subst c; omega
      exact farAdj haR hbR hcR ab ac bc (mem_filter.mp hb).2 (mem_filter.mp hc).2 (by omega)
    have bFar (a : V) (ha : a ∈ P) : (B.filter (fun b => ¬ G.Adj a b)).card ≤ 2 := by
      apply cliqueSize
      intro b hb c hc bc
      obtain ⟨haR,xa,da⟩ := pMem ha
      obtain ⟨hbR,xb,db⟩ := bMem (mem_filter.mp hb).1
      obtain ⟨hcR,xc,dc⟩ := bMem (mem_filter.mp hc).1
      have ab : a ≠ b := fun h => by subst b; omega
      have ac : a ≠ c := fun h => by subst c; omega
      exact farAdj haR hbR hcR ab ac bc (mem_filter.mp hb).2 (mem_filter.mp hc).2 (by omega)
    have splitP (a : V) :
        (P.filter (G.Adj a)).card+(P.filter (fun b => ¬ G.Adj a b)).card = P.card :=
      card_filter_add_card_filter_not (s := P) (G.Adj a)
    have splitB (a : V) :
        (B.filter (G.Adj a)).card+(B.filter (fun b => ¬ G.Adj a b)).card = B.card :=
      card_filter_add_card_filter_not (s := B) (G.Adj a)
    have pFour : P.card ≤ 4 := by
      obtain ⟨a,ha⟩ := card_pos.mp bPos
      have := splitP a
      have := nearP a
      have := pFar a ha
      omega
    have bFive : B.card ≤ 5 := by
      obtain ⟨a,ha⟩ := card_pos.mp pPos
      have := splitB a
      have := nearB a
      have := bFar a ha
      omega
    have shortScore (U : Finset V) (cap : ∀ a ∈ U, G.degree a ≤ 7) :
        (∑ a ∈ U, (G.degree a-2)) ≤ 5*U.card := by
      have sum := sum_le_sum (s := U) (fun a ha => show G.degree a-2 ≤ 5 by have := cap a ha; omega)
      rw [Nat.mul_comm 5]
      simpa only [sum_const,nsmul_eq_mul,Nat.cast_id] using sum
    have sumB : (∑ a ∈ B, (G.degree a-2)) = B.card*4 := by
      rw [sum_congr rfl fun a ha => by rw [(bMem ha).2.2],sum_const,nsmul_eq_mul,Nat.cast_id]
    have scoreEq : (∑ a ∈ P, (G.degree a-2))+B.card*4 = scoreTwo := by
      rw [← sumB]
      exact sum_filter_add_sum_filter_not Y (fun a => 7 ≤ G.degree a) (fun a => G.degree a-2)
    by_cases nine : ∃ a ∈ P, G.degree a = 9
    · obtain ⟨a,ha,da⟩ := nine
      obtain ⟨haR,xa,_⟩ := pMem ha
      have sub : B ⊆ B.filter (G.Adj a) := by
        intro b hb
        obtain ⟨hbR,xb,db⟩ := bMem hb
        have ne : a ≠ b := fun eq => by subst b; omega
        exact mem_filter.mpr ⟨hb,shortAdj haR hbR ne (by omega)⟩
      have bfew := (card_le_card sub).trans (nearB a)
      have low (b : V) (hb : b ∈ P.erase a) : G.degree b ≤ 7 := by
        obtain ⟨ne,hbP⟩ := mem_erase.mp hb
        obtain ⟨hbR,xb,db⟩ := pMem hbP
        have sw := switchPair haR hbR (fun eq => ne eq.symm)
        omega
      have score := shortScore (P.erase a) low
      have split := sum_erase_add (s := P) (fun a => G.degree a-2) ha
      rw [da] at split
      rw [card_erase_of_mem ha] at score
      omega
    · have allEight (a : V) (ha : a ∈ P) : G.degree a ≤ 8 := by
        have := maximum a
        by_contra! above
        exact nine ⟨a,ha,by omega⟩
      have score := scoreY 6 (fun a ha => by have := allEight a ha; omega)
      have fourLight (four : 4 ≤ P.card) (a : V) (ha : a ∈ P) : G.degree a ≤ 7 := by
        by_contra! high
        obtain ⟨haR,xa,da⟩ := pMem ha
        have sub : P.erase a ⊆ P.filter (G.Adj a) := by
          intro b hb
          obtain ⟨ne,hbP⟩ := mem_erase.mp hb
          obtain ⟨hbR,xb,db⟩ := pMem hbP
          exact mem_filter.mpr ⟨hbP,shortAdj haR hbR (fun eq => ne eq.symm) (by omega)⟩
        have many := (card_le_card sub).trans (nearP a)
        rw [card_erase_of_mem ha] at many
        omega
      by_cases pSize : P.card = 4
      · have light := scoreY 5 (fun a ha => by have := fourLight (by omega) a ha; omega)
        have bSize : B.card = 5 := by omega
        have count (a : V) (ha : a ∈ P) : (B.filter (G.Adj a)).card = 3 := by
          have := nearB a
          have := bFar a ha
          have := splitB a
          omega
        have equal :
            (∑ a ∈ P, (B.filter (G.Adj a)).card) = ∑ b ∈ B, (P.filter (G.Adj b)).card := by
          simp only [card_filter]
          rw [sum_comm]
          simp only [G.adj_comm]
        rw [sum_congr rfl count,sum_const,nsmul_eq_mul,Nat.cast_id,pSize] at equal
        have upper := sum_le_sum (s := B) fun b _ => nearP b
        simp only [sum_const,nsmul_eq_mul,Nat.cast_id,bSize] at upper
        omega
      · have pSize : P.card = 3 := by omega
        have bSize : B.card = 5 := by omega
        let high := P.filter (fun a => G.degree a = 8)
        have few : high.card ≤ 1 := by
          by_contra! many
          obtain ⟨a,ha,b,hb,ne⟩ := Finset.one_lt_card.mp many
          obtain ⟨haP,da⟩ := mem_filter.mp ha
          obtain ⟨hbP,db⟩ := mem_filter.mp hb
          obtain ⟨haR,xa,_⟩ := pMem haP
          obtain ⟨hbR,xb,_⟩ := pMem hbP
          have edge := shortAdj haR hbR ne (by omega)
          have dis : Disjoint (B.filter (G.Adj a)) (B.filter (G.Adj b)) :=
            disjoint_left.mpr fun c ca cb =>
              tf {a,b,c} (is3Clique_triple_iff.mpr ⟨edge,(mem_filter.mp ca).2,(mem_filter.mp cb).2⟩)
          have contain : B.filter (G.Adj a) ∪ B.filter (G.Adj b) ⊆ B :=
            union_subset (filter_subset ..) (filter_subset ..)
          have left := splitB a
          have right := splitB b
          have leftFar := bFar a haP
          have rightFar := bFar b hbP
          have bound := card_le_card contain
          rw [card_union_of_disjoint dis] at bound
          omega
        have sum : (∑ a ∈ P, (G.degree a-2)) ≤ P.card*5+high.card := by
          have point (a : V) (ha : a ∈ P) :
              G.degree a-2 ≤ 5+(if G.degree a = 8 then 1 else 0) := by
            have := allEight a ha
            split <;> omega
          have bound := sum_le_sum point
          simp only [sum_add_distrib,sum_const,nsmul_eq_mul,Nat.cast_id,← card_filter] at bound
          exact bound
        omega

theorem twice_neighbor_degree_mass_le_91 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (m : G.edgeFinset.card = 91) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ a, 6 ≤ G.degree a) (maximum : ∀ a, G.degree a ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) : 2*(∑ a ∈ G.neighborFinset v, G.degree a) ≤ 3*G.degree v+95 := by
  have := minimum v
  have := maximum v
  rcases (show G.degree v = 6 ∨ G.degree v = 7 ∨ G.degree v = 8 ∨ G.degree v = 9 by omega)
    with d | d | d | d
  · have bound := sum_le_sum (s := G.neighborFinset v) fun a _ => maximum a
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,G.card_neighborFinset_eq_degree,d] at bound
    omega
  · have := degree_seven_neighbor_mass_91 G tf m bad minimum maximum saturated v d
    omega
  · have := degree_eight_neighbor_mass_91 G tf m bad minimum maximum v d
    omega
  · have mass := degree_nine_neighbor_mass_91 G tf m bad minimum maximum v d
    have bound := mass.1
    omega

end N5Reduction
