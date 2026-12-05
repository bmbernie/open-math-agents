import Erdos23MinimumSix91

namespace N5Reduction

open Finset SimpleGraph Erdos23Dense
open scoped Classical

/-- A 92-edge obstruction of minimum degree seven cannot have a degree-nine vertex. -/
theorem degree_nine_impossible_of_minimum_seven_92 (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (edges : G.edgeFinset.card = 92) (bad : ∀ c, 52 ≤ loss G c univ)
    (minimum : ∀ x, 7 ≤ G.degree x) (maximum : ∀ x, G.degree x ≤ 9)
    (saturated : ∀ a b, a ≠ b → ¬ G.Adj a b → ∃ y, G.Adj a y ∧ G.Adj b y)
    (v : V) (dv : G.degree v = 9) : False := by
  let S := G.neighborFinset v
  let T : Finset V := Sᶜ
  let R := T.erase v
  let x := degreeOn G S
  let H := ∑ a ∈ S, G.degree a
  let e := (G.induce (T : Finset V)).edgeFinset.card
  let Q := R.filter (fun a => x a = 1)
  let Y := R.filter (fun a => x a = 2)
  have ind (a : V) (ha : a ∈ S) (b : V) (hb : b ∈ S) : ¬ G.Adj a b := by
    intro edge
    exact tf {v,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v a).mp ha,(G.mem_neighborFinset v b).mp hb,edge⟩)
  have hEq : H + e = 92 := (core_edges_and_degrees G S ind).trans edges
  have hLo : 63 ≤ H := by
    have counts : S.card = 9 := (G.card_neighborFinset_eq_degree v).trans dv
    have lo := sum_le_sum (s := S) (fun a _ => minimum a)
    simpa [H, counts] using lo
  have eLo : 26 ≤ e := by
    have sw := independentCore_cross_switch_bound G S ∅ ind (by simp) (by simp) bad
    simpa [e,T] using sw
  have xPos (a : V) (ha : a ∈ R) : 1 ≤ x a := by
    have ne : v ≠ a := (mem_erase.mp ha).1.symm
    have absent : ¬ G.Adj v a := fun h =>
      (mem_compl.mp (mem_of_mem_erase ha)) ((G.mem_neighborFinset v a).mpr h)
    obtain ⟨b, hvb, hab⟩ := saturated v a ne absent
    have hb : b ∈ coreProfile G S a := mem_filter.mpr ⟨(G.mem_neighborFinset v b).mpr hvb,hab⟩
    rw [show x a = (coreProfile G S a).card from (coreProfile_card_eq_degreeOn G S a).symm]
    exact card_pos.mpr ⟨b,hb⟩
  have single (a : V) (ha : a ∈ R) : 26 + G.degree a ≤ e + 2 * x a := by
    have sw := independentCore_cross_switch_bound G S {a} ind (by simp)
      (singleton_subset_iff.mpr (mem_of_mem_erase ha)) bad
    simpa only [sum_singleton] using sw
  have emptyQ : Q = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro a ha
    have point := mem_filter.mp ha
    have := single a point.1
    have := minimum a
    omega
  have sizeY : Y.card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ne
    obtain ⟨ha, pa⟩ := mem_filter.mp ha
    obtain ⟨hb, pb⟩ := mem_filter.mp hb
    have pair := cross_pair_switch_bound G S ind bad
      (mem_of_mem_erase ha) (mem_of_mem_erase hb) ne
    have da := minimum a
    have db := minimum b
    change 26 + G.degree a + G.degree b ≤ e + 2 * (x a + x b) + 2 at pair
    omega
  have massY : (∑ a ∈ Y, (G.degree a - 2)) ≤ 5 := by
    have bound (a : V) (ha : a ∈ Y) : G.degree a - 2 ≤ 5 := by
      obtain ⟨ha, pa⟩ := mem_filter.mp ha
      have := single a ha
      omega
    have leSum := sum_le_sum (s := Y) bound
    simp only [sum_const, nsmul_eq_mul, Nat.cast_id] at leSum
    omega
  have tangent := neighborhood_tangent_with_edge_count G tf 92 edges (by decide) bad
    (fun a => (by decide : 3 ≤ 7).trans (minimum a)) maximum v xPos
  change 696 ≤ 69 * G.degree v + (10 - G.degree v) * H +
    2 * (∑ a ∈ Q, G.degree a) + (∑ a ∈ Y, (G.degree a - 2)) at tangent
  rw [dv, emptyQ, sum_empty] at tangent
  omega

#print axioms degree_nine_impossible_of_minimum_seven_92
end N5Reduction


