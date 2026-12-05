import WeightedSwitchGraph
import Erdos23MinimumSeven91

/-! Small weighted obstructions which are simpler to prove by neighborhood counts. -/

namespace Erdos23SwitchSat

open Finset SimpleGraph N5Reduction
open scoped Classical

private theorem ramseyNineExclude (K : ℕ) (w : List ℕ) (size : w.length = 9)
    (low : ∀ U : Finset (Fin w.length), U.card = 4 → K ≤ ∑ i ∈ U, w.get i)
    (G : SimpleGraph V) (S : Finset V) (f : Fin w.length ↪ V)
    (tf : G.CliqueFree 3) (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b)
    (bad : ∀ c, 52 ≤ loss G c univ) (inside : ∀ i, f i ∈ Sᶜ)
    (dom : ∀ i, w.get i+2*degreeOn G S (f i) ≤ G.degree (f i))
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+K) : False := by
  let Q := (univ : Finset (Fin w.length)).map f
  have qCard : Q.card = 9 := by simp [Q,size]
  obtain ⟨A,sub,aCard,free⟩ := independent_four_of_nine G tf Q (by omega)
  let U := univ.filter (fun i : Fin w.length => f i ∈ A)
  have image : U.map f = A := by
    ext a
    constructor
    · intro mem
      obtain ⟨i,hi,rfl⟩ := mem_map.mp mem
      exact (mem_filter.mp hi).2
    · intro mem
      obtain ⟨i,hi,rfl⟩ := mem_map.mp (sub mem)
      exact mem_map.mpr ⟨i,mem_filter.mpr ⟨mem_univ _,mem⟩,rfl⟩
  have Ucard : U.card = 4 := by rw [← card_map f,image,aCard]
  have lower := low U Ucard
  have gainLower :
      (∑ a ∈ U, w.get a) ≤ ∑ a ∈ A, (G.degree a-2*degreeOn G S a) := by
    rw [← image,sum_map]
    exact sum_le_sum fun a _ => by have := dom a; omega
  have into : A ⊆ Sᶜ := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub ha)
    exact inside i
  have positive (a : V) (ha : a ∈ A) : 2*degreeOn G S a ≤ G.degree a := by
    obtain ⟨i,_,rfl⟩ := mem_map.mp (sub ha)
    have := dom i
    omega
  have upper := independent_gain_bound G S A K ind free bad into positive budget
  omega

private def ramseyEightWeights : List ℕ := [2,2,2,2,2,2,2,2,2]
private def ramseySevenWeights : List ℕ := [2,2,2,2,2,2,2,2,1]

def ramseyEightSeed : GraphSeed :=
  ⟨8,ramseyEightWeights,(by decide +kernel),(by decide +kernel),
    ramseyNineExclude 8 ramseyEightWeights rfl (by decide +kernel)⟩

def ramseySevenSeed : GraphSeed :=
  ⟨7,ramseySevenWeights,(by decide +kernel),(by decide +kernel),
    ramseyNineExclude 7 ramseySevenWeights rfl (by decide +kernel)⟩

private abbrev oneThreeWeights : List ℕ := [3,2,2,2,2,2,2,2,2,2,2]

private theorem oneThreeTail (i : Fin 11) (ne : i ≠ 0) : oneThreeWeights.get i = 2 := by
  fin_cases i <;> first | exact (ne rfl).elim | rfl

private theorem oneThreeExclude (G : SimpleGraph V) (S : Finset V)
    (f : Fin oneThreeWeights.length ↪ V) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (bad : ∀ c, 52 ≤ loss G c univ)
    (inside : ∀ i, f i ∈ Sᶜ)
    (dom : ∀ i, oneThreeWeights.get i+2*degreeOn G S (f i) ≤ G.degree (f i))
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+9) : False := by
  let a := f 0
  let L := ((univ : Finset (Fin 11)).erase 0).map f
  let C := L.filter (G.Adj a)
  let D := L.filter (fun b => ¬ G.Adj a b)
  let g (b : V) := G.degree b-2*degreeOn G S b
  have cardL : L.card = 10 := by
    rw [show L = ((univ : Finset (Fin 11)).erase 0).map f from rfl,card_map]
    decide +kernel
  have notL : a ∉ L := by
    intro h
    obtain ⟨i,hi,eq⟩ := mem_map.mp h
    exact (mem_erase.mp hi).1 (f.injective eq)
  have gA : 3 ≤ g a := by
    have d := dom 0
    change 3+2*degreeOn G S a ≤ G.degree a at d
    change 3 ≤ G.degree a-2*degreeOn G S a
    omega
  have gL (b : V) (hb : b ∈ L) : b ∈ Sᶜ ∧ 2 ≤ g b := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hb
    have d := dom i
    rw [oneThreeTail i (mem_erase.mp hi).1] at d
    refine ⟨inside i,?_⟩
    change 2 ≤ G.degree (f i)-2*degreeOn G S (f i)
    omega
  have notBigger (U : Finset V) (sub : U ⊆ L)
      (indU : ∀ b ∈ U, ∀ c ∈ U, ¬ G.Adj b c) : (∑ b ∈ U, g b)+1 ≤ 9 := by
    apply independent_gain_bound G S U 9 ind indU bad (fun b hb => (gL b (sub hb)).1) ?_ budget
    intro b hb
    have lo := (gL b (sub hb)).2
    change 2 ≤ G.degree b-2*degreeOn G S b at lo
    omega
  have cSmall : C.card ≤ 4 := by
    have h := notBigger C (filter_subset ..) (fun b hb c hc e =>
      tf {a,b,c} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hb).2,(mem_filter.mp hc).2,e⟩))
    have lower := sum_le_sum (s := C) (fun b hb => (gL b (mem_filter.mp hb).1).2)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at lower
    omega
  have dSmall : D.card ≤ 5 := by
    by_contra! many
    obtain ⟨U,sub,cardU,indU⟩ := Erdos23Dense.independent_triple G tf D (by omega)
    have subL : U ⊆ L := sub.trans (filter_subset ..)
    have ha : a ∉ U := fun h => notL (subL h)
    have free (b : V) (hb : b ∈ insert a U) (c : V) (hc : c ∈ insert a U) : ¬ G.Adj b c := by
      rcases mem_insert.mp hb with e | hb <;> rcases mem_insert.mp hc with e' | hc
      · subst b; subst c; exact G.irrefl
      · subst b; exact (mem_filter.mp (sub hc)).2
      · subst c; exact fun edge => (mem_filter.mp (sub hb)).2 edge.symm
      · exact indU b hb c hc
    have subT : insert a U ⊆ Sᶜ := insert_subset (inside 0) (fun b hb => (gL b (subL hb)).1)
    have positive (b : V) (hb : b ∈ insert a U) : 2*degreeOn G S b ≤ G.degree b := by
      rcases mem_insert.mp hb with rfl | hb
      · change 3 ≤ G.degree a-2*degreeOn G S a at gA
        omega
      · have lo := (gL b (subL hb)).2
        change 2 ≤ G.degree b-2*degreeOn G S b at lo
        omega
    have upper := independent_gain_bound G S (insert a U) 9 ind free bad subT positive budget
    change (∑ b ∈ insert a U, g b)+1 ≤ 9 at upper
    rw [sum_insert ha] at upper
    have lower := sum_le_sum (s := U) (fun b hb => (gL b (subL hb)).2)
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id,cardU] at lower
    omega
  have split : C.card+D.card = 10 := (card_filter_add_card_filter_not (s := L) (G.Adj a)).trans cardL
  omega

def oneThreeSeed : GraphSeed :=
  ⟨9,oneThreeWeights,(by decide +kernel),(by decide +kernel),oneThreeExclude⟩

private abbrev twoFourWeights : List ℕ := [4,4,2,2,2,2,2,2,2]

private theorem twoFourTail (i : Fin 9) (lo : 2 ≤ i.val) : twoFourWeights.get i = 2 := by
  fin_cases i <;> first | rfl | contradiction

private theorem mass_four_one_edge (G : SimpleGraph V) {a b c d : V}
    (ab : G.Adj a b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d)
    (notAC : ¬ G.Adj a c) (notAD : ¬ G.Adj a d)
    (notBC : ¬ G.Adj b c) (notBD : ¬ G.Adj b d) (notCD : ¬ G.Adj c d) :
    mass G {a,b,c,d} = 2 := by
  have aNot : a ∉ ({b,c,d} : Finset V) := by simp [ab.ne,ac,ad]
  have bNot : b ∉ ({c,d} : Finset V) := by simp [bc,bd]
  have cNot : c ∉ ({d} : Finset V) := by simp [cd]
  change (∑ i ∈ ({a,b,c,d} : Finset V), ∑ j ∈ ({a,b,c,d} : Finset V), w G i j) = 2
  simp only [sum_insert aNot,sum_insert bNot,sum_insert cNot,sum_singleton]
  have notCA : ¬ G.Adj c a := fun h => notAC h.symm
  have notDA : ¬ G.Adj d a := fun h => notAD h.symm
  have notCB : ¬ G.Adj c b := fun h => notBC h.symm
  have notDB : ¬ G.Adj d b := fun h => notBD h.symm
  have notDC : ¬ G.Adj d c := fun h => notCD h.symm
  simp [w,ab,ab.symm,notAC,notAD,notBC,notBD,notCD,notCA,notDA,notCB,notDB,notDC]

set_option maxHeartbeats 700000 in
private theorem twoFourExclude (G : SimpleGraph V) (S : Finset V)
    (f : Fin twoFourWeights.length ↪ V) (tf : G.CliqueFree 3)
    (ind : ∀ a ∈ S, ∀ b ∈ S, ¬ G.Adj a b) (bad : ∀ c, 52 ≤ loss G c univ)
    (inside : ∀ i, f i ∈ Sᶜ)
    (dom : ∀ i, twoFourWeights.get i+2*degreeOn G S (f i) ≤ G.degree (f i))
    (budget : (G.induce (Sᶜ : Finset V)).edgeFinset.card ≤ 25+10) : False := by
  let a := f 0
  let b := f 1
  let L := (univ.filter (fun i : Fin 9 => 2 ≤ i.val)).map f
  let x := degreeOn G S
  let g (c : V) := G.degree c-2*x c
  have ab : a ≠ b := fun h => by have q := f.injective h; exact (by decide : (0 : Fin 9) ≠ 1) q
  have cardL : L.card = 7 := by rw [show L = (univ.filter (fun i : Fin 9 => 2 ≤ i.val)).map f from rfl,card_map]; decide
  have low (c : V) (hc : c ∈ L) : c ∈ Sᶜ ∧ 2+2*x c ≤ G.degree c := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hc
    have d := dom i
    rw [twoFourTail i (mem_filter.mp hi).2] at d
    exact ⟨inside i,d⟩
  have aL (c : V) (hc : c ∈ L) : a ≠ c := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hc
    intro equal
    have eq := f.injective equal
    have lo := (mem_filter.mp hi).2
    rw [← eq] at lo
    contradiction
  have bL (c : V) (hc : c ∈ L) : b ≠ c := by
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hc
    intro equal
    have eq := f.injective equal
    have lo := (mem_filter.mp hi).2
    rw [← eq] at lo
    contradiction
  have da : 4+2*x a ≤ G.degree a := dom 0
  have db : 4+2*x b ≤ G.degree b := dom 1
  have nearFree (c : V) :
      ∀ i ∈ L.filter (G.Adj c), ∀ j ∈ L.filter (G.Adj c), ¬ G.Adj i j := by
    intro i hi j hj adj
    exact tf {c,i,j} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hi).2,(mem_filter.mp hj).2,adj⟩)
  have lowFree (U : Finset V) (sub : U ⊆ L) (free : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j) :
      U.card ≤ 4 := by
    have upper := independent_gain_bound G S U 10 ind free bad
      (fun c hc => (low c (sub hc)).1) (fun c hc => by
        have := (low c (sub hc)).2
        change 2*x c ≤ G.degree c
        omega) budget
    change (∑ c ∈ U, g c)+1 ≤ 10 at upper
    have bound := sum_le_sum (s := U) fun c hc => show 2 ≤ g c by
      have := (low c (sub hc)).2
      change 2 ≤ G.degree c-2*x c
      omega
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
    omega
  have joinedFree (U : Finset V) (sub : U ⊆ L) (free : ∀ i ∈ U, ∀ j ∈ U, ¬ G.Adj i j)
      {z : V} (zOut : z ∈ Sᶜ) (fresh : z ∉ L) (degree : 4+2*x z ≤ G.degree z)
      (none : ∀ i ∈ U, ¬ G.Adj z i) : U.card ≤ 2 := by
    have cover : insert z U ⊆ Sᶜ := insert_subset zOut (fun c hc => (low c (sub hc)).1)
    have indep (i : V) (hi : i ∈ insert z U) (j : V) (hj : j ∈ insert z U) : ¬ G.Adj i j := by
      rcases mem_insert.mp hi with ei | hi <;> rcases mem_insert.mp hj with ej | hj
      · subst i; subst j; exact G.irrefl
      · subst i; exact none j hj
      · subst j; exact fun edge => none i hi edge.symm
      · exact free i hi j hj
    have dpos (i : V) (hi : i ∈ insert z U) : 2*degreeOn G S i ≤ G.degree i := by
      rcases mem_insert.mp hi with eq | hi
      · subst i
        change 2*x z ≤ G.degree z
        omega
      · have := (low i (sub hi)).2
        change 2*x i ≤ G.degree i
        omega
    have upper := independent_gain_bound G S (insert z U) 10 ind indep bad cover dpos budget
    change (∑ c ∈ insert z U, g c)+1 ≤ 10 at upper
    rw [sum_insert (fun h => fresh (sub h))] at upper
    have gz : 4 ≤ g z := by change 4 ≤ G.degree z-2*x z; omega
    have bound := sum_le_sum (s := U) fun c hc => show 2 ≤ g c by
      have := (low c (sub hc)).2
      change 2 ≤ G.degree c-2*x c
      omega
    simp only [sum_const,nsmul_eq_mul,Nat.cast_id] at bound
    omega
  have aFresh : a ∉ L := fun h => aL a h rfl
  have bFresh : b ∉ L := fun h => bL b h rfl
  have outA : a ∈ Sᶜ := inside 0
  have outB : b ∈ Sᶜ := inside 1
  by_cases edge : G.Adj a b
  · let N := L.filter (G.Adj a)
    let M := L.filter (G.Adj b)
    let D := L.filter (fun c => ¬ G.Adj a c ∧ ¬ G.Adj b c)
    have nSize : N.card ≤ 2 := joinedFree N (filter_subset ..) (nearFree a) outB bFresh db
      (fun c hc e => tf {a,b,c} (is3Clique_triple_iff.mpr ⟨edge,(mem_filter.mp hc).2,e⟩))
    have mSize : M.card ≤ 2 := joinedFree M (filter_subset ..) (nearFree b) outA aFresh da
      (fun c hc e => tf {a,b,c} (is3Clique_triple_iff.mpr ⟨edge,e,(mem_filter.mp hc).2⟩))
    have dSize : D.card ≤ 2 := by
      by_contra! many
      obtain ⟨T,sub,size⟩ := exists_subset_card_eq (show 3 ≤ D.card by omega)
      apply tf T
      refine ⟨?_,size⟩
      intro c hc d hd cd
      obtain ⟨hcL,hac,hbc⟩ := mem_filter.mp (sub hc)
      obtain ⟨hdL,had,hbd⟩ := mem_filter.mp (sub hd)
      by_contra no
      have ea := aL c hcL
      have ead := aL d hdL
      have eb := bL c hcL
      have ebd := bL d hdL
      have notA : a ∉ ({b,c,d} : Finset V) := by simp [ab,ea,ead]
      have notB : b ∉ ({c,d} : Finset V) := by simp [eb,ebd]
      have notC : c ∉ ({d} : Finset V) := by simp [cd]
      have subT : ({a,b,c,d} : Finset V) ⊆ Sᶜ := insert_subset outA
        (insert_subset outB (insert_subset (low c hcL).1 (singleton_subset_iff.mpr (low d hdL).1)))
      have sw := cross_switch_mass_bound G S {a,b,c,d} ind bad subT
      simp only [sum_insert notA,sum_insert notB,sum_insert notC,sum_singleton] at sw
      have m := mass_four_one_edge G edge ea ead eb ebd cd hac had hbc hbd no
      have lc := (low c hcL).2
      have ld := (low d hdL).2
      change 26+(G.degree a+(G.degree b+(G.degree c+G.degree d))) ≤
        (G.induce (Sᶜ : Finset V)).edgeFinset.card+2*(x a+(x b+(x c+x d)))+mass G {a,b,c,d} at sw
      omega
    have cover : L ⊆ (N ∪ M) ∪ D := by
      intro c hc
      by_cases ac : G.Adj a c
      · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hc,ac⟩))
      · by_cases bc : G.Adj b c
        · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hc,bc⟩))
        · exact mem_union_right _ (mem_filter.mpr ⟨hc,ac,bc⟩)
    have upper := (card_le_card cover).trans (card_union_le (N ∪ M) D)
    have small := card_union_le N M
    omega
  · let N := L.filter (G.Adj a)
    let D := L.filter (fun c => ¬ G.Adj a c)
    have nSize := lowFree N (filter_subset ..) (nearFree a)
    have cover (c : V) (hc : c ∈ D) : G.Adj b c := by
      obtain ⟨hcL,ac⟩ := mem_filter.mp hc
      by_contra bc
      have ea := aL c hcL
      have eb := bL c hcL
      have aNot : a ∉ ({b,c} : Finset V) := by simp [ab,ea]
      have bNot : b ∉ ({c} : Finset V) := by simp [eb]
      have subT : ({a,b,c} : Finset V) ⊆ Sᶜ :=
        insert_subset outA (insert_subset outB (singleton_subset_iff.mpr (low c hcL).1))
      have sw := cross_switch_mass_bound G S {a,b,c} ind bad subT
      simp only [sum_insert aNot,sum_insert bNot,sum_singleton] at sw
      have zero : mass G {a,b,c} = 0 := by
        rw [mass_triple_edges G ab ea eb]
        simp [w,edge,ac,bc]
      have lc := (low c hcL).2
      change 26+(G.degree a+(G.degree b+G.degree c)) ≤
        (G.induce (Sᶜ : Finset V)).edgeFinset.card+2*(x a+(x b+x c))+mass G {a,b,c} at sw
      omega
    have dFree (c : V) (hc : c ∈ D) (d : V) (hd : d ∈ D) : ¬ G.Adj c d := fun e =>
      tf {b,c,d} (is3Clique_triple_iff.mpr ⟨cover c hc,cover d hd,e⟩)
    have dSize := joinedFree D (filter_subset ..) dFree outA aFresh da (fun c hc => (mem_filter.mp hc).2)
    have split : N.card+D.card = L.card := card_filter_add_card_filter_not (s := L) (G.Adj a)
    omega

def twoFourSeed : GraphSeed :=
  ⟨10,twoFourWeights,(by decide +kernel),(by decide +kernel),twoFourExclude⟩

end Erdos23SwitchSat
