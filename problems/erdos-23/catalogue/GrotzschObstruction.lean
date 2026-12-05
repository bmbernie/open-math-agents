import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
The Grötzsch graph, with the vertex weights of Häggkvist's construction, gives
a minimum-degree obstruction for candidate extremal graphs on 23 vertices.
-/

open Finset SimpleGraph
open scoped BigOperators

namespace Erdos23Catalogue

/-- Adjacency in the Mycielskian of the pentagon. The vertices (0,dots,4) are
the original pentagon, (5,dots,9) are its shadows, and (10) is the apex. -/
def grotzschAdj (i j : Fin 11) : Bool :=
  let a := min i.val j.val
  let b := max i.val j.val
  if b = 10 then decide (5 ≤ a ∧ a < 10)
  else if a < 5 then decide ((a + 1) % 5 = b % 5 ∨ (b % 5 + 1) % 5 = a)
  else false

private def weight (i : Fin 11) : ℕ :=
  if i.val < 5 then 3 else if i.val < 10 then 2 else 4

private theorem sum_weight : ∑ i : Fin 11, weight i = 29 := by
  decide +kernel

set_option maxRecDepth 20000 in
set_option maxHeartbeats 30000000 in
private theorem independent_weight_le :
    ∀ s : Fin 11 → Bool,
      (∀ i j, s i = true → s j = true → grotzschAdj i j = false) →
      (∑ i : Fin 11, if s i then weight i else 0) ≤ 10 := by
  decide +kernel

private abbrev ThreeTriples := Fin 3 ⊕ (Fin 3 ⊕ Fin 3)

private def good_triple_mask (s : ThreeTriples → Bool) (p : Fin 3) : Prop :=
  s (.inl p) = true ∧ s (.inr (.inl p)) = true ∧
    ∀ j : Fin 3, j ≠ p → s (.inr (.inr j)) = true

private instance (s : ThreeTriples → Bool) (p : Fin 3) : Decidable (good_triple_mask s p) := by
  unfold good_triple_mask
  infer_instance

set_option maxRecDepth 15000 in
set_option maxHeartbeats 20000000 in
set_option synthInstance.maxSize 512 in
private theorem heavy_three_triples :
    ∀ s : ThreeTriples → Bool,
      (∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr (.inl j)) = false) →
      (∀ i : Fin 3, s (.inl i) = true → s (.inr (.inr i)) = false) →
      (∀ i : Fin 3, s (.inr (.inl i)) = true → s (.inr (.inr i)) = false) →
      3 < (∑ i : ThreeTriples, if s i then (1 : ℕ) else 0) →
      good_triple_mask s 0 ∨ good_triple_mask s 1 ∨ good_triple_mask s 2 := by
  decide +kernel

section

open scoped Classical

private theorem weighted_neighbors_le {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (f : Fin 11 → V)
    (hf : ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j)) (v : V) :
    (∑ i : Fin 11, if G.Adj v (f i) then weight i else 0) ≤ 10 := by
  let s (i : Fin 11) : Bool := decide (G.Adj v (f i))
  change (∑ i : Fin 11, if G.Adj v (f i) then weight i else 0) ≤ 10
  convert independent_weight_le s (fun i j hi hj => ?_) using 1
  · simp [s]
  · by_contra hh
    have hij := hf i j (Bool.eq_true_of_not_eq_false hh)
    have hi' : G.Adj v (f i) := of_decide_eq_true hi
    have hj' : G.Adj v (f j) := of_decide_eq_true hj
    exact G.isIndepSet_neighborSet_of_triangleFree ht v hi' hj' hij.ne hij

/-- Any triangle-free host of the Grötzsch graph has minimum degree at most
`10 / 29` of its order. The map need only preserve the listed adjacencies. -/
theorem minimumDegree_le_of_grotzsch_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (f : Fin 11 → V)
    (hf : ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j)) :
    29 * d ≤ 10 * Fintype.card V := by
  calc
    29 * d = ∑ i : Fin 11, weight i * d := by rw [← Finset.sum_mul, sum_weight]
    _ ≤ ∑ i : Fin 11, weight i * G.degree (f i) :=
      Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hd (f i))
    _ = ∑ v : V, ∑ i : Fin 11, if G.Adj v (f i) then weight i else 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← G.card_neighborFinset_eq_degree, Finset.card_eq_sum_ones, Finset.mul_sum]
      simp only [Nat.mul_one]
      change _ = ∑ v : V, if G.Adj v (f i) then weight i else 0
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext v
      simp [G.adj_comm]
    _ ≤ ∑ _v : V, 10 :=
      Finset.sum_le_sum fun v _ => weighted_neighbors_le G ht f hf v
    _ = 10 * Fintype.card V := by simp [Nat.mul_comm]

theorem no_grotzsch_map_fin23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) :
    ¬ ∃ f : Fin 11 → Fin 23, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  rintro ⟨f, hf⟩
  have h := minimumDegree_le_of_grotzsch_map G ht 8 hd f hf
  norm_num at h

private theorem exists_heavy_neighbor {I V : Type*} [Fintype I] [Fintype V]
    (G : SimpleGraph V) (d t : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (f : I → V) (hcount : Fintype.card V * t < Fintype.card I * d) :
    ∃ w, t < ∑ i : I, if G.Adj w (f i) then 1 else 0 := by
  by_contra! h
  have hlo : Fintype.card I * d ≤ ∑ i : I, G.degree (f i) := by
    calc
      Fintype.card I * d = ∑ _i : I, d := by simp
      _ ≤ ∑ i : I, G.degree (f i) := Finset.sum_le_sum fun i _ => hd (f i)
  have hhi : (∑ i : I, G.degree (f i)) ≤ Fintype.card V * t := by
    calc
      (∑ i : I, G.degree (f i)) =
          ∑ i : I, ∑ w : V, if G.Adj w (f i) then 1 else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← G.card_neighborFinset_eq_degree, ← Finset.sum_filter, ← Finset.card_eq_sum_ones]
        congr 1
        ext w
        simp [G.adj_comm]
      _ = ∑ w : V, ∑ i : I, if G.Adj w (f i) then 1 else 0 := Finset.sum_comm
      _ ≤ ∑ _w : V, t := Finset.sum_le_sum fun w _ => h w
      _ = Fintype.card V * t := by simp
  exact (not_le_of_gt hcount) (hlo.trans hhi)

private abbrev TwoTriples := Fin 3 ⊕ Fin 3

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
private theorem heavy_two_triples :
    ∀ s : TwoTriples → Bool,
      (∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr j) = false) →
      2 < (∑ i : TwoTriples, if s i then (1 : ℕ) else 0) →
      (∀ i, s (.inl i) = true) ∨ (∀ i, s (.inr i) = true) := by
  decide +kernel

private theorem nonadj_of_common_neighbor {V : Type*} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) {x u v : V} (hu : G.Adj x u) (hv : G.Adj x v) :
    ¬ G.Adj u v := by
  intro huv
  exact G.isIndepSet_neighborSet_of_triangleFree ht x hu hv huv.ne huv

private theorem exists_common_side_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d)
    (a b : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j)) :
    ∃ x, (∀ i, G.Adj x (a i)) ∨ (∀ i, G.Adj x (b i)) := by
  let f : TwoTriples → V := Sum.elim a b
  have hc : Fintype.card V * 2 < Fintype.card TwoTriples * d := by
    have h : Fintype.card TwoTriples = 6 := by decide
    rw [h]
    omega
  obtain ⟨x, hx⟩ := exists_heavy_neighbor G d 2 hd f hc
  let s (i : TwoTriples) : Bool := decide (G.Adj x (f i))
  have hs : ∀ i j : Fin 3, i ≠ j → s (.inl i) = true → s (.inr j) = false := by
    intro i j hij hi
    apply decide_eq_false
    intro hj
    exact nonadj_of_common_neighbor G ht (of_decide_eq_true hi) hj (hcross i j hij)
  have hmass : 2 < (∑ i : TwoTriples, if s i then (1 : ℕ) else 0) := by
    simpa [s] using hx
  rcases heavy_two_triples s hs hmass with h | h
  · exact ⟨x, Or.inl fun i => of_decide_eq_true (h i)⟩
  · exact ⟨x, Or.inr fun i => of_decide_eq_true (h i)⟩

private theorem exists_common_opposite_neighbor {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d)
    (a b c : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i)) :
    ∃ x, ∃ p : Fin 3, G.Adj x (a p) ∧ G.Adj x (b p) ∧
      ∀ j : Fin 3, j ≠ p → G.Adj x (c j) := by
  let f : ThreeTriples → V := Sum.elim a (Sum.elim b c)
  have hc : Fintype.card V * 3 < Fintype.card ThreeTriples * d := by
    have h : Fintype.card ThreeTriples = 9 := by decide
    rw [h]
    omega
  obtain ⟨x, hx⟩ := exists_heavy_neighbor G d 3 hd f hc
  let s (i : ThreeTriples) : Bool := decide (G.Adj x (f i))
  have hs (i j : ThreeTriples) (hij : G.Adj (f i) (f j)) :
      s i = true → s j = false := by
    intro hi
    apply decide_eq_false
    intro hj
    exact nonadj_of_common_neighbor G ht (of_decide_eq_true hi) hj hij
  have hmass : 3 < (∑ i : ThreeTriples, if s i then (1 : ℕ) else 0) := by
    simpa [s] using hx
  have he : ∃ p, good_triple_mask s p := by
    rcases heavy_three_triples s (fun i j hij => hs _ _ (hcross i j hij))
      (fun i => hs _ _ (hac i)) (fun i => hs _ _ (hbc i)) hmass with h | h | h
    · exact ⟨0, h⟩
    · exact ⟨1, h⟩
    · exact ⟨2, h⟩
  obtain ⟨p, ha, hb, hc⟩ := he
  exact ⟨x, p, of_decide_eq_true ha, of_decide_eq_true hb, fun j hj =>
    of_decide_eq_true (hc j hj)⟩

set_option maxHeartbeats 5000000 in
private theorem grotzsch_map_of_configuration {V : Type*} (G : SimpleGraph V)
    (a b c : Fin 3 → V) (x q : V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i))
    (hxb : ∀ i, G.Adj x (b i))
    (hcc : ∀ j, j ≠ 0 → G.Adj (c 0) (c j))
    (hqa : G.Adj q (a 1)) (hqb : G.Adj q (b 1)) (hqc : G.Adj q (c 2)) :
    ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  let f : Fin 11 → V := ![a 1, b 0, c 0, c 2, b 2, x, c 1, a 2, a 0, q, b 1]
  refine ⟨f, fun i j hij => ?_⟩
  fin_cases i <;> fin_cases j <;> norm_num [grotzschAdj] at hij
  all_goals
    simp [f]
    first
    | exact hcross _ _ (by decide)
    | exact (hcross _ _ (by decide)).symm
    | exact hac _
    | exact (hac _).symm
    | exact hbc _
    | exact (hbc _).symm
    | exact hxb _
    | exact (hxb _).symm
    | exact hcc _ (by decide)
    | exact (hcc _ (by decide)).symm
    | exact hqa
    | exact hqa.symm
    | exact hqb
    | exact hqb.symm
    | exact hqc
    | exact hqc.symm

private theorem grotzsch_map_of_hexagon_aux {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hcount : Fintype.card V < 3 * d) (a b c : Fin 3 → V) (x : V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hac : ∀ i, G.Adj (a i) (c i)) (hbc : ∀ i, G.Adj (b i) (c i))
    (hxb : ∀ i, G.Adj x (b i)) :
    ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
  obtain ⟨t, p, hta, htb, htc⟩ :=
    exists_common_opposite_neighbor G ht d hd hcount a b c hcross hac hbc
  let c' (i : Fin 3) := if i = p then t else c i
  have hac' (i : Fin 3) : G.Adj (a i) (c' i) := by
    by_cases hi : i = p
    · simpa [c', hi] using hta.symm
    · simpa [c', hi] using hac i
  have hbc' (i : Fin 3) : G.Adj (b i) (c' i) := by
    by_cases hi : i = p
    · simpa [c', hi] using htb.symm
    · simpa [c', hi] using hbc i
  have hcc' (i : Fin 3) (hi : i ≠ p) : G.Adj (c' p) (c' i) := by
    simpa [c', hi] using htc i hi
  have finish (j k : Fin 3) (hjp : j ≠ p) (hkp : k ≠ p) (hjk : j ≠ k)
      (q : V) (hqa : G.Adj q (a j)) (hqb : G.Adj q (b j)) (hqc : G.Adj q (c' k)) :
      ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
    let r : Fin 3 → Fin 3 := ![p, j, k]
    have hr : Function.Injective r := by
      intro s u he
      fin_cases s <;> fin_cases u <;> simp [r] at he ⊢ <;> aesop
    refine grotzsch_map_of_configuration G (a ∘ r) (b ∘ r) (c' ∘ r) x q
      (fun s u hsu => hcross _ _ (fun he => hsu (hr he)))
      (fun s => hac' (r s)) (fun s => hbc' (r s)) (fun s => hxb (r s))
      (fun s hs => hcc' (r s) (fun he => hs (hr (by simpa [r] using he)))) ?_ ?_ ?_
    · simpa [r] using hqa
    · simpa [r] using hqb
    · simpa [r] using hqc
  let j : Fin 3 := p + 1
  let k : Fin 3 := p + 2
  have hjp : j ≠ p := by fin_cases p <;> decide
  have hkp : k ≠ p := by fin_cases p <;> decide
  have hjk : j ≠ k := by fin_cases p <;> decide
  let u : Fin 3 → V := ![a j, b j, c' k]
  let v : Fin 3 → V := ![a k, b k, c' j]
  have huv (s t : Fin 3) (hst : s ≠ t) : G.Adj (u s) (v t) := by
    fin_cases s <;> fin_cases t <;> norm_num at hst
    · simpa [u, v] using hcross j k hjk
    · simpa [u, v] using hac' j
    · simpa [u, v] using (hcross k j hjk.symm).symm
    · simpa [u, v] using hbc' j
    · simpa [u, v] using (hac' k).symm
    · simpa [u, v] using (hbc' k).symm
  obtain ⟨q, hq | hq⟩ := exists_common_side_neighbor G ht d hd hcount u v huv
  · exact finish j k hjp hkp hjk q (hq 0) (hq 1) (hq 2)
  · exact finish k j hkp hjp hjk.symm q (hq 0) (hq 1) (hq 2)

/-- A triangle-free graph with minimum degree greater than `10/29` of its order
has no induced hexagon whose opposite pairs have common neighbors.
The local configuration follows Łuczak, Polcyn and Reiher, Lemma 3.1. -/
theorem no_hexagon_of_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ v, d ≤ G.degree v)
    (hbound : 10 * Fintype.card V < 29 * d) (a b : Fin 3 → V)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hcommon : ∀ i, ∃ c, G.Adj (a i) c ∧ G.Adj (b i) c) :
    False := by
  choose c hac hbc using hcommon
  have hcount : Fintype.card V < 3 * d := by omega
  have hmap : ∃ f : Fin 11 → V, ∀ i j, grotzschAdj i j = true → G.Adj (f i) (f j) := by
    obtain ⟨x, hxa | hxb⟩ := exists_common_side_neighbor G ht d hd hcount a b hcross
    · exact grotzsch_map_of_hexagon_aux G ht d hd hcount b a c x
        (fun i j hij => (hcross j i hij.symm).symm) hbc hac hxa
    · exact grotzsch_map_of_hexagon_aux G ht d hd hcount a b c x hcross hac hbc hxb
  obtain ⟨f, hf⟩ := hmap
  exact (not_le_of_gt hbound) (minimumDegree_le_of_grotzsch_map G ht d hd f hf)

/-- In a maximal triangle-free graph, distinct nonadjacent vertices have a common neighbor. -/
theorem exists_common_neighbor_of_maximal {V : Type*} {G : SimpleGraph V}
    (h : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    {x y : V} (hne : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ z, G.Adj x z ∧ G.Adj y z := by
  obtain ⟨s, hx, hy, hsx, hsy⟩ := G.exists_of_maximal_cliqueFree_not_adj h hne hn
  have hc := hsx.card_eq
  rw [Finset.card_insert_of_notMem hx] at hc
  obtain ⟨z, rfl⟩ := Finset.card_eq_one.mp (show s.card = 1 by omega)
  exact ⟨z, hsx.isClique (by simp) (by simp) (by simpa using hx),
    hsy.isClique (by simp) (by simp) (by simpa using hy)⟩

/-- In a maximal triangle-free graph with minimum degree above `10/29` of its
order, the two shores of an induced hexagon cannot occur. -/
theorem no_hexagon_of_maximal_minDegree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hm : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G) (d : ℕ)
    (hd : ∀ v, d ≤ G.degree v) (hbound : 10 * Fintype.card V < 29 * d)
    (a b : Fin 3 → V) (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hopp : ∀ i, a i ≠ b i ∧ ¬ G.Adj (a i) (b i)) : False :=
  no_hexagon_of_minDegree G hm.1 d hd hbound a b hcross fun i =>
    exists_common_neighbor_of_maximal hm (hopp i).1 (hopp i).2

theorem no_hexagon_fin23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hd : ∀ v, 8 ≤ G.degree v) (a b : Fin 3 → Fin 23)
    (hcross : ∀ i j, i ≠ j → G.Adj (a i) (b j))
    (hcommon : ∀ i, ∃ c, G.Adj (a i) c ∧ G.Adj (b i) c) :
    False :=
  no_hexagon_of_minDegree G ht 8 hd (by decide) a b hcross hcommon

end

end Erdos23Catalogue
