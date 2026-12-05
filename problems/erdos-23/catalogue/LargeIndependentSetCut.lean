import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Combinatorics.SimpleGraph.Bipartite
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Tactic

/-!
# Independent sets of size thirteen

This is the large-independent-set argument by @synthrosai from Left to Solve
desk notes 86740, 86767, and 86816. The Lean proof is adapted from
`Erdos23.erdos_23.variants.n5.R2.H1.R1.H1.R3` at upstream commit `6c26315`.
The numerical certificate uses Mantel's bound on the twelve-vertex core.
-/

namespace Erdos23Catalogue

open SimpleGraph Finset
open scoped BigOperators Classical


/- Large-independent-set argument by @synthrosai (n5 desk notes 86740, 86767, 86816). -/
/- Removing a large independent set

Choose thirteen independent vertices and write B for the graph on the other
twelve. If B has at most 25 edges, the partition already suffices. Otherwise
choose a vertex r of B uniformly, cut its neighbourhood from its complement,
and put each of the thirteen vertices opposite most of its neighbours.

For an independent set I of neighbours in B, let K be the sum of their
degrees and t the number of vertices outside I. The edges outside I satisfy
Mantel's bound 4(e − K) ≤ t². Averaging over r bounds the loss on edges
incident to I by min(K, |I|t − K) / 12. Cauchy–Schwarz bounds the sum of
squared degrees on I and on its complement. The finite inequality below
combines these bounds to make the expected total loss strictly below 26. -/

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem num_twelve (e : ℕ) (he : 26 ≤ e) (hu : e ≤ 36) :
    ∀ (h : Fin 13) (K : Fin 37), K.val ≤ e → K.val ≤ h.val * (12 - h.val) →
      4 * (e - K.val) ≤ (12 - h.val)^2 →
      12 * e + 13 * min K.val (h.val * (12 - h.val) - K.val) <
        312 + K.val^2 / max 1 h.val + (2 * e - K.val)^2 / max 1 (12 - h.val) := by
  interval_cases e <;> decide +kernel

private theorem turan_small : ∀ t : Fin 13,
    4 * ((t.val^2-(t.val%2)^2)*(2-1)/(2*2)+(t.val%2).choose 2) ≤ t.val^2 := by
  decide +kernel

open scoped Classical in
/-- Count the edges incident to an independent set and apply Mantel on its complement. -/
theorem independent_incidence_bound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (tf : B.CliqueFree 3) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) (small : Iᶜ.card ≤ 12) :
    let K := ∑ i ∈ I, B.degree i
    K ≤ B.edgeFinset.card ∧ 4*(B.edgeFinset.card-K) ≤ Iᶜ.card^2 := by
  classical
  let H := B.between (I : Set V) (Iᶜ : Finset V)
  have disj : Disjoint (I : Set V) (Iᶜ : Finset V) := by
    rw [Finset.coe_compl]; exact disjoint_compl_right
  have hb : H.IsBipartiteWith I (Iᶜ : Finset V) := between_isBipartiteWith disj
  have hs : H ≤ B := between_le
  have same (x : V) (hx : x ∈ I) : H.degree x = B.degree x := by
    rw [← H.card_neighborFinset_eq_degree, ← B.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [mem_neighborFinset]
    exact ⟨fun h => hs h,fun h => ⟨h,Or.inl ⟨hx,mem_compl.mpr (fun hy => ind x hx y hy h)⟩⟩⟩
  have kept : (∑ x ∈ I, B.degree x) = H.edgeFinset.card := by
    rw [← isBipartiteWith_sum_degrees_eq_card_edges hb]
    exact sum_congr rfl (fun x h => (same x h).symm)
  let T := Iᶜ
  let D := B.induce (T : Set V)
  have omitted : B.edgeFinset \ H.edgeFinset ⊆
      D.edgeFinset.map ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩ := by
    intro e he
    induction e using Sym2.ind with
    | h x y =>
      obtain ⟨xy,nh⟩ := mem_sdiff.mp he
      have adj : B.Adj x y := by simpa using xy
      have notBetween : ¬H.Adj x y := by simpa using nh
      have xt : x ∈ T := by
        apply mem_compl.mpr
        intro xi
        exact notBetween ⟨adj,Or.inl ⟨xi, mem_compl.mpr (fun yi => ind x xi y yi adj)⟩⟩
      have yt : y ∈ T := by
        apply mem_compl.mpr
        intro yi
        exact notBetween ⟨adj,Or.inr ⟨mem_compl.mpr (fun xi => ind x xi y yi adj),yi⟩⟩
      refine mem_map.mpr ⟨s(⟨x,xt⟩, ⟨y,yt⟩), ?_, by simp⟩
      exact mem_edgeFinset.mpr (show D.Adj ⟨x,xt⟩ ⟨y,yt⟩ from adj)
  have dc : D.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have dt := dc.card_edgeFinset_le (r:=2)
  have cardT : Fintype.card ↑(↑T : Set V) = T.card := by simp
  dsimp only at dt
  rw [cardT] at dt
  have numer : 4*((T.card^2-(T.card%2)^2)*(2-1)/(2*2)+(T.card%2).choose 2) ≤ T.card^2 :=
    turan_small ⟨T.card,by change Iᶜ.card < 13; omega⟩
  have size := card_le_card omitted
  rw [card_map] at size
  have part : (B.edgeFinset \ H.edgeFinset).card + H.edgeFinset.card = B.edgeFinset.card :=
    card_sdiff_add_card_eq_card (edgeFinset_mono hs)
  dsimp only
  rw [kept]
  refine ⟨(edgeFinset_mono hs |> card_le_card), ?_⟩
  have count : B.edgeFinset.card - H.edgeFinset.card ≤ D.edgeFinset.card := by omega
  exact (Nat.mul_le_mul_left 4 count).trans ((Nat.mul_le_mul_left 4 dt).trans numer)

open scoped Classical in
/-- Bound the loss of extending all core neighborhood cuts to an independent profile. -/
theorem independent_neighborhood_penalty {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (I : Finset V) (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let K := ∑ x ∈ I, B.degree x
    let k (x : V) := (I.filter (B.Adj x)).card
    K ≤ I.card * Iᶜ.card ∧ (∑ x, min (k x) (I.card - k x)) ≤
      min (min K (I.card * Iᶜ.card - K)) (I.card / 2 * Iᶜ.card) := by
  classical
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  have total : (∑ x, k x) = K := by
    simp only [k,card_filter,K]
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact sum_congr rfl (fun x _ => by simp only [adj_comm])
  have zeroI (x : V) (hx : x ∈ I) : k x = 0 := by
    apply Finset.card_eq_zero.mpr
    exact Finset.filter_eq_empty_iff.mpr (ind x hx)
  have kt : (∑ x ∈ I', k x) = K := by
    have q := sum_add_sum_compl I k
    have z : (∑ x ∈ I, k x) = 0 := sum_eq_zero zeroI
    change _ + (∑ x ∈ I', k x) = _ at q
    omega
  have k_le (x : V) : k x ≤ I.card := card_filter_le _ _
  have capacity : K ≤ I.card*I'.card := by
    have q := sum_le_sum (s:=I') (fun x _ => k_le x)
    simpa [kt,Nat.mul_comm] using q
  have total_min : (∑ x, min (k x) (I.card-k x)) ≤ min K (I.card*I'.card-K) := by
    have L := sum_le_sum (s:=univ) (fun x _ => min_le_left (k x) (I.card-k x))
    rw [total] at L
    apply le_min L
    have z : (∑ x ∈ I, min (k x) (I.card-k x)) = 0 :=
      sum_eq_zero (fun x hx => by simp [zeroI x hx])
    have q := sum_add_sum_compl I (fun x => min (k x) (I.card-k x))
    change _ + (∑ x ∈ I', _) = _ at q
    have R := sum_le_sum (s:=I') (fun x _ => min_le_right (k x) (I.card-k x))
    have ksum : (∑ x ∈ I', ((I.card-k x)+k x)) = I'.card*I.card := by
      calc
        _ = ∑ _x ∈ I', I.card := sum_congr rfl (fun x _ => Nat.sub_add_cancel (k_le x))
        _ = _ := by simp
    rw [sum_add_distrib,kt,Nat.mul_comm] at ksum
    omega
  refine ⟨capacity, le_min total_min ?_⟩
  have z : (∑ x ∈ I, min (k x) (I.card-k x)) = 0 :=
    sum_eq_zero fun x hx => by simp [zeroI x hx]
  rw [← sum_add_sum_compl I, z, zero_add]
  calc
    (∑ x ∈ I', min (k x) (I.card-k x)) ≤ ∑ _ ∈ I', I.card / 2 := by
      apply sum_le_sum
      intro x _
      have hk := k_le x
      omega
    _ = I.card / 2 * I'.card := by simp [Nat.mul_comm]


open scoped Classical in
/-- For each independent neighbour set in a twelve-vertex core, sum the losses
from uniformly chosen neighbourhood cuts. The sum of degree squares counts
the retained core edges over all twelve choices. -/
private theorem twelve_independent_bound {V : Type*} [Fintype V] [DecidableEq V]
    (B : SimpleGraph V) (order : Fintype.card V = 12) (tf : B.CliqueFree 3)
    (many : 26 ≤ B.edgeFinset.card) (I : Finset V)
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y) :
    let k (x : V) := (I.filter (B.Adj x)).card
    12*B.edgeFinset.card + 13*(∑ x, min (k x) (I.card-k x)) <
      312+(∑ x, B.degree x ^ 2) := by
  classical
  let I' := Iᶜ
  let k (x : V) := (I.filter (B.Adj x)).card
  let K := ∑ i ∈ I, B.degree i
  let e := B.edgeFinset.card
  let s₁ := ∑ i ∈ I, B.degree i ^ 2
  let s₂ := ∑ i ∈ I', B.degree i ^ 2
  have partI : I.card + I'.card = 12 := by
    have bound := card_le_univ I
    rw [order] at bound
    simp only [I',card_compl,order]
    omega
  have cardI : I.card ≤ 12 := by omega
  have cardT : I'.card ≤ 12 := by omega
  have Tdef : I'.card = 12-I.card := by omega
  obtain ⟨Ke,em⟩ := independent_incidence_bound B tf I ind cardT
  change K ≤ e at Ke
  change 4*(e-K) ≤ I'.card^2 at em
  obtain ⟨capacity, bound⟩ := independent_neighborhood_penalty B I ind
  have total_min : (∑ x, min (k x) (I.card-k x)) ≤ min K (I.card * I'.card - K) :=
    bound.trans (min_le_left _ _)
  have ds := sum_add_sum_compl I (fun x => B.degree x)
  rw [B.sum_degrees_eq_twice_card_edges] at ds
  change K+(∑ x ∈ I', B.degree x)=2*e at ds
  have dT : (∑ x ∈ I', B.degree x) = 2*e-K := by omega
  have sqs := sum_add_sum_compl I (fun x => B.degree x ^ 2)
  change s₁+s₂ = _ at sqs
  have c₁ := sq_sum_le_card_mul_sum_sq (s:=I) (f:=fun x => B.degree x)
  have c₂ := sq_sum_le_card_mul_sum_sq (s:=I') (f:=fun x => B.degree x)
  rw [dT] at c₂
  change K^2 ≤ I.card*s₁ at c₁
  change _ ≤ I'.card*s₂ at c₂
  have divide (z h s : ℕ) (p : z ≤ h*s) : z / max 1 h ≤ s := by
    calc
      _ ≤ (max 1 h*s)/(max 1 h) := Nat.div_le_div_right (p.trans (Nat.mul_le_mul_right s (le_max_right 1 h)))
      _ = s := Nat.mul_div_cancel_left s (by positivity)
  have b₁ := divide _ _ _ c₁
  have b₂ := divide _ _ _ c₂
  have emax : e ≤ 36 := by
    have bound := tf.card_edgeFinset_le (r := 2)
    change B.edgeFinset.card ≤ _
    norm_num [order] at bound
    exact bound
  have num := num_twelve e many emax ⟨I.card, by omega⟩ ⟨K, by omega⟩ Ke
    (Tdef ▸ capacity) (Tdef ▸ em)
  dsimp only at num
  rw [← Tdef] at num
  change 12*e+13*(∑ x, min (k x) (I.card-k x)) < _
  omega

open scoped Classical in
private theorem ordered_edges {V : Type*} [Fintype V] (B : SimpleGraph V) [DecidableRel B.Adj] :
    (∑ x, ∑ y, if B.Adj x y then 1 else 0) = 2*B.edgeFinset.card := by
  classical
  rw [← B.sum_degrees_eq_twice_card_edges]
  apply sum_congr rfl
  intro x _
  simp [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter, Finset.sum_boole]

private theorem even_cost (G : SimpleGraph (Fin 25)) (f : Fin 25 → Bool) :
    2 ∣ ∑ i, ∑ j, if G.Adj i j ∧ f i = f j then (1 : ℕ) else 0 := by
  classical
  let M : SimpleGraph (Fin 25) := {
    Adj := fun i j => G.Adj i j ∧ f i = f j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => G.loopless.irrefl _ h.1⟩ }
  exact ⟨M.edgeFinset.card, ordered_edges M⟩

open scoped Classical in
/-- Sum the losses of the cuts between a vertex neighborhood and its complement. -/
theorem sum_neighborhood_cut_loss {V : Type*} [Fintype V] (B : SimpleGraph V) (tf : B.CliqueFree 3) :
    (∑ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)) + 2*(∑ x, B.degree x^2) = Fintype.card V*(2*B.edgeFinset.card) := by
  classical
  let leg (r x y : V) : ℕ := if B.Adj x y ∧ B.Adj r x then 1 else 0
  have point (r x y : V) :
      (if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then 1 else 0) + leg r x y + leg r y x =
      (if B.Adj x y then 1 else 0) := by
    have no : ¬(B.Adj x y ∧ B.Adj r x ∧ B.Adj r y) := fun ⟨xy,rx,ry⟩ =>
      tf {r,x,y} (is3Clique_triple_iff.mpr ⟨rx,ry,xy⟩)
    by_cases xy : B.Adj x y <;> by_cases rx : B.Adj r x <;> by_cases ry : B.Adj r y <;>
      simp_all [leg, adj_comm]
  have once (r : V) : (∑ x,∑ y, leg r x y) = ∑ x ∈ B.neighborFinset r, B.degree x := by
    rw [neighborFinset_eq_filter,sum_filter]
    apply sum_congr rfl
    intro x _
    by_cases rx : B.Adj r x
    · simp [leg,rx,← B.card_neighborFinset_eq_degree,neighborFinset_eq_filter,Finset.sum_boole]
    · simp [leg,rx]
  have byRoot (r : V) : (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0) + 2*(∑ x ∈ B.neighborFinset r, B.degree x) = 2*B.edgeFinset.card := by
    have e := ordered_edges B
    have sums := sum_congr (s₁:=(univ : Finset V)) rfl (fun x _ =>
      sum_congr (s₁:=(univ : Finset V)) rfl (fun y _ => point r x y))
    simp only [sum_add_distrib] at sums
    have swap : (∑ x,∑ y,leg r y x) = ∑ x,∑ y,leg r x y := sum_comm
    rw [swap,once] at sums
    change _ + _ + _ = _ at sums
    omega
  have transposed : (∑ r,∑ x ∈ B.neighborFinset r, B.degree x) = ∑ x, B.degree x^2 := by
    simp_rw [neighborFinset_eq_filter, sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    rw [← sum_filter,sum_const,smul_eq_mul,sq]
    congr 1
    rw [← B.card_neighborFinset_eq_degree, neighborFinset_eq_filter]
    congr 1
    ext y
    simp [adj_comm]
  have total := sum_congr (s₁:=(univ : Finset V)) rfl (fun r _ => byRoot r)
  simp only [sum_add_distrib,← mul_sum,transposed,sum_const,card_univ,smul_eq_mul] at total
  rw [total]
  ring

open scoped Classical in
/-- A triangle-free graph on 25 vertices with an independent set of at least 13
vertices admits a bipartite spanning subgraph after at most 25 deletions. -/
theorem cut_of_large_independent (G : SimpleGraph (Fin 25)) (tf : G.CliqueFree 3)
    (S : Finset (Fin 25)) (size : 13 ≤ S.card)
    (ind : ∀ a ∈ S, ∀ a' ∈ S, ¬ G.Adj a a') :
    ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
  classical
  obtain ⟨A,sub,order⟩ := exists_subset_card_eq size
  let U := Aᶜ
  let B : SimpleGraph U := G.induce (U : Set (Fin 25))
  let I (a : A) : Finset U := univ.filter fun u => G.Adj (a : Fin 25) (u : Fin 25)
  have aorder : Fintype.card A = 13 := by rwa [Fintype.card_coe]
  have uorder : Fintype.card U = 12 := by simp [U,order]
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI (a : A) (x : U) (hx : x ∈ I a) (y : U) (hy : y ∈ I a) : ¬ B.Adj x y :=
    fun xy => tf {(a:Fin 25),(x:Fin 25),(y:Fin 25)}
      (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,xy⟩)
  have splitSum (w : Fin 25 → ℕ) :
      (∑ x, w x) = (∑ a : A,w a)+(∑ u : U,w u) := by
    rw [Finset.sum_coe_sort,Finset.sum_coe_sort]
    exact (sum_add_sum_compl A w).symm
  have extend (b : U → Bool)
      (bound : (∑ u : U,∑ z : U, if B.Adj u z ∧ b u = b z then 1 else 0) +
        2*(∑ a : A, min (((I a).filter (fun u => b u = true)).card)
          ((I a).card-((I a).filter (fun u => b u = true)).card)) < 52) :
      ∃ f : Fin 25 → Bool, (∑ x,∑ y, if G.Adj x y ∧ f x=f y then (1:ℕ) else 0) ≤ 50 := by
    let k (a : A) := ((I a).filter (fun u => b u = true)).card
    let choice (a : A) := decide (k a ≤ (I a).card-k a)
    let col (x : Fin 25) := if ha : x ∈ A then choice ⟨x,ha⟩
      else b ⟨x,mem_compl.mpr ha⟩
    let f (x y : Fin 25) : ℕ := if G.Adj x y ∧ col x = col y then 1 else 0
    have ca (a : A) : col a = choice a := by simp [col,a.property]
    have cu (u : U) : col u = b u := by simp [col,mem_compl.mp u.property]
    have sym (x y : Fin 25) : f x y = f y x := by simp [f,adj_comm,eq_comm]
    have uu (u z : U) : f u z = (if B.Adj u z ∧ b u = b z then 1 else 0) := by
      simp [f,cu,B]
    have aa (a a' : A) : f a a' = 0 := by
      simp [f,ind a (sub a.property) a' (sub a'.property)]
    have red (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = true then 1 else 0) = k a := by
      rw [← card_filter]
      apply congrArg Finset.card
      ext u
      simp [I]
    have blue (a : A) : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
        (I a).card-k a := by
      have q := Finset.card_filter_add_card_filter_not (fun u : U => b u = true) (s:=I a)
      have q' : (∑ u : U, if G.Adj (a:Fin 25) (u:Fin 25) ∧ b u = false then 1 else 0) =
          ((I a).filter (fun u => ¬b u = true)).card := by
        rw [← card_filter]
        apply congrArg Finset.card
        ext u
        simp [I]
      change k a + _ = _ at q
      omega
    have towards (a : A) : (∑ u : U, f a u) = min (k a) ((I a).card-k a) := by
      by_cases pick : k a ≤ (I a).card-k a
      · have colA : choice a = true := by simp [choice,pick]
        simpa [f,ca,cu,colA,eq_comm (a:=true),min_eq_left pick] using red a
      · have colA : choice a = false := by simp [choice,pick]
        simpa [f,ca,cu,colA,eq_comm (a:=false),min_eq_right (by omega : (I a).card-k a ≤ k a)]
          using blue a
    have atA (a : A) : (∑ x, f a x) = ∑ u : U, f a u := by
      rw [splitSum]; simp [aa]
    have atU (u : U) : (∑ x, f u x) = (∑ a : A, f a u) + ∑ z : U, f u z := by
      rw [splitSum]
      exact congrArg (fun t : ℕ => t + ∑ z : U, f u z) (sum_congr rfl (fun a _ => sym u a))
    refine ⟨col,?_⟩
    have ev := even_cost G col
    change 2 ∣ ∑ x,∑ y,f x y at ev
    change (∑ x,∑ y,f x y) ≤ 50
    suffices h : (∑ x,∑ y,f x y) < 52 by omega
    rw [splitSum (fun x => ∑ y, f x y)]
    simp_rw [atA,atU]
    rw [sum_add_distrib,show (∑ u : U,∑ a : A,f a u) = ∑ a : A,∑ u : U,f a u from sum_comm]
    simp_rw [towards,uu]
    change _ + 2*(∑ a : A,min (k a) ((I a).card-k a)) < 52 at bound
    omega
  by_cases many : 26 ≤ B.edgeFinset.card
  · let k (a : A) (r : U) := ((I a).filter (B.Adj r)).card
    let loss (a : A) (r : U) := min (k a r) ((I a).card-k a r)
    have single (a : A) : 12*B.edgeFinset.card+13*(∑ r,loss a r) < 312+(∑ x, B.degree x^2) :=
      twelve_independent_bound (V:=U) B uorder tfB many (I a) (indI a)
    have total := sum_le_sum (s:=(univ : Finset A)) (fun a _ =>
      show (12*B.edgeFinset.card + 13*(∑ r,loss a r))+1 ≤ _ from single a)
    simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,aorder,smul_eq_mul] at total
    have core : (∑ r : U,(∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0))+2*(∑ x : U,B.degree x^2) =
        12*(2*B.edgeFinset.card) := by
      have q := sum_neighborhood_cut_loss (V:=U) B tfB
      rw [uorder] at q
      convert! q using 1
    have someRoot : ∃ r, (∑ x, ∑ y, if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1:ℕ) else 0)+2*(∑ a,loss a r) < 52 := by
      by_contra! bad
      have no := sum_le_sum (s:=(univ : Finset U)) (fun r _ => bad r)
      simp only [sum_add_distrib,←mul_sum,sum_const,card_univ,uorder,smul_eq_mul] at no
      rw [show (∑ r,∑ a, loss a r) = ∑ a,∑ r, loss a r from sum_comm] at no
      omega
    obtain ⟨r,hr⟩ := someRoot
    apply extend (fun u => decide (B.Adj r u))
    convert! hr using 1
    simp only [loss,k,decide_eq_decide,decide_eq_true_eq]
  · apply extend (fun _ => true)
    simp only [and_true,filter_true,Nat.sub_self,Nat.min_zero,sum_const_zero,mul_zero,add_zero]
    calc
      _ = 2*B.edgeFinset.card := ordered_edges (V:=U) B
      _ < 52 := by omega


end Erdos23Catalogue
