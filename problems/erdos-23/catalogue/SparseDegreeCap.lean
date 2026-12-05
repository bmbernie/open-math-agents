import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import FiniteFlagRows

/-!
Degree restrictions for a potential low-minimum-degree obstruction on twenty-three vertices.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Erdos23Catalogue

private noncomputable def edgeWeight {V : Type*} (G : SimpleGraph V) (x y : V) : ℕ :=
  if G.Adj x y then 1 else 0

private theorem edgeWeight_degree {V : Type*} [Fintype V] (G : SimpleGraph V) (x : V) :
    (∑ y, edgeWeight G x y) = G.degree x := by
  unfold edgeWeight
  rw [sum_boole, ← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter]
  rfl

private theorem sum_neighbor_degrees_le_of_bad_cut (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (v : Fin 23) : 20 + (∑ x ∈ G.neighborFinset v, G.degree x) ≤ G.edgeFinset.card := by
  let c (x : Fin 23) := decide (G.Adj v x)
  let mono (x y : Fin 23) : ℕ := if G.Adj x y ∧ c x = c y then 1 else 0
  let row (x y : Fin 23) : ℕ := if G.Adj v x then edgeWeight G x y else 0
  have hpoint (x y : Fin 23) : mono x y + row x y + row y x = edgeWeight G x y := by
    by_cases hxy : G.Adj x y
    · by_cases hx : G.Adj v x
      · have hy : ¬G.Adj v y := fun hy =>
          G.isIndepSet_neighborSet_of_triangleFree ht v hx hy hxy.ne hxy
        simp [mono, row, c, hx, hy, edgeWeight, hxy]
      · by_cases hy : G.Adj v y <;> simp [mono, row, c, hx, hy, hxy, hxy.symm, edgeWeight]
    · simp [mono, row, hxy, edgeWeight, show ¬G.Adj y x from fun h => hxy h.symm]
  have hs := sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun y _ => hpoint x y
  have hrow : (∑ x, ∑ y, row x y) = ∑ x ∈ G.neighborFinset v, G.degree x := by
    simp only [row, ← ite_sum_zero, edgeWeight_degree, ← sum_filter, ← G.neighborFinset_eq_filter]
  simp only [sum_add_distrib] at hs
  rw [sum_comm (f := fun x y => row y x), hrow] at hs
  simp only [edgeWeight_degree, G.sum_degrees_eq_twice_card_edges] at hs
  have hlose := hbad c
  change 38 < ∑ x, ∑ y, mono x y at hlose
  omega

private theorem sum_neighbor_degrees (G : SimpleGraph (Fin 23)) :
    (∑ v, ∑ x ∈ G.neighborFinset v, G.degree x) = ∑ x, G.degree x ^ 2 := by
  simp_rw [G.neighborFinset_eq_filter, sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun x _ => ?_
  calc
    (∑ v, if G.Adj v x then G.degree x else 0) =
        ∑ v, if G.Adj x v then G.degree x else 0 := by
      exact sum_congr rfl fun v _ => by rw [G.adj_comm v x]
    _ = G.degree x ^ 2 := by
      rw [← sum_filter, ← G.neighborFinset_eq_filter, sum_const, Nat.nsmul_eq_mul,
        G.card_neighborFinset_eq_degree, pow_two]

private theorem degree_square_lower (d : ℕ) : 19 * d ≤ d ^ 2 + 90 := by
  have hz : 0 ≤ ((d : ℤ) - 9) * ((d : ℤ) - 10) := by
    by_cases hd : d ≤ 9
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
    · exact mul_nonneg (by omega) (by omega)
  exact_mod_cast (show (19 : ℤ) * d ≤ (d : ℤ) ^ 2 + 90 by nlinarith)

private theorem degree_square_lower_small (d : ℕ) (hd : d ≤ 7) : 19 * d + 6 ≤ d ^ 2 + 90 := by
  have hz : (2 : ℤ) * 3 ≤ (9 - (d : ℤ)) * (10 - (d : ℤ)) :=
    mul_le_mul (by omega) (by omega) (by decide) (by omega)
  exact_mod_cast (show (19 : ℤ) * d + 6 ≤ (d : ℤ) ^ 2 + 90 by nlinarith)

/-- A triangle-free graph on twenty-three vertices with a vertex of degree at
most seven and no cut losing at most nineteen edges has at most 106 edges. -/
theorem edges_le_106_of_sparse23_low_obstruction (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3) (v : Fin 23) (hd : G.degree v ≤ 7)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) :
    G.edgeFinset.card ≤ 106 := by
  have hupper := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_neighbor_degrees_le_of_bad_cut G ht hbad x
  simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul,
    sum_neighbor_degrees] at hupper
  have hpoint (x : Fin 23) :
      19 * G.degree x + (if x = v then 6 else 0) ≤ G.degree x ^ 2 + 90 := by
    by_cases h : x = v
    · subst x
      simpa using degree_square_lower_small (G.degree v) hd
    · simpa [h] using degree_square_lower (G.degree x)
  have hlower := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ => hpoint x
  simp only [sum_add_distrib, ← mul_sum, G.sum_degrees_eq_twice_card_edges, sum_ite_eq',
    mem_univ, if_true, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at hlower
  rw [← Nat.mul_assoc] at hlower
  omega

private theorem mantel {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (ht : G.CliqueFree 3) : G.edgeFinset.card ≤ Fintype.card V ^ 2 / 4 := by
  have hbound := CliqueFree.card_edgeFinset_le (r := 2) ht
  dsimp only at hbound
  have hchoose : (Fintype.card V % 2).choose 2 = 0 :=
    Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  simp only [hchoose, add_zero, Nat.reduceSub, mul_one, Nat.reduceMul] at hbound
  exact hbound.trans (Nat.div_le_div_right (Nat.sub_le _ _))

private theorem edges_in_non_neighbors_ge (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) (v : Fin 23) :
    20 ≤ (G.induce (((univ.erase v) \ G.neighborFinset v : Finset (Fin 23)) :
      Set (Fin 23))).edgeFinset.card := by
  let W : Finset (Fin 23) := univ.erase v \ G.neighborFinset v
  let H := G.induce (W : Set (Fin 23))
  let c (x : Fin 23) := decide (G.Adj v x)
  have hmem (x : Fin 23) : x ∈ W ↔ x ≠ v ∧ ¬G.Adj v x := by
    simp [W, G.mem_neighborFinset]
  have hpoint (x y : Fin 23) : (G.Adj x y ∧ c x = c y) ↔
      G.Adj x y ∧ x ∈ W ∧ y ∈ W := by
    rw [hmem, hmem]
    constructor
    · rintro ⟨hxy, heq⟩
      have hx : ¬G.Adj v x := by
        intro hx
        have hy : G.Adj v y := by simpa [c, hx] using heq.symm
        exact G.isIndepSet_neighborSet_of_triangleFree ht v hx hy hxy.ne hxy
      have hy : ¬G.Adj v y := by simpa [c, hx] using heq
      exact ⟨hxy, ⟨fun h => hy (h ▸ hxy), hx⟩, ⟨fun h => hx (h ▸ hxy.symm), hy⟩⟩
    · rintro ⟨hxy, ⟨_, hx⟩, ⟨_, hy⟩⟩
      exact ⟨hxy, by simp [c, hx, hy]⟩
  have heq : (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) =
      2 * H.edgeFinset.card := by
    calc
      _ = ∑ x ∈ W, ∑ y ∈ W, edgeWeight G x y := by
        rw [← show (univ : Finset (Fin 23)).filter (fun x => x ∈ W) = W by simp]
        simp_rw [sum_filter, ite_sum_zero]
        refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
        by_cases hx : x ∈ W <;> by_cases hy : y ∈ W <;>
          simp [hpoint, hx, hy, edgeWeight]
      _ = (∑ x : ↥W, ∑ y : ↥W, edgeWeight H x y) := by
        rw [← sum_coe_sort]
        refine sum_congr rfl fun x _ => ?_
        rw [← sum_coe_sort]
        rfl
      _ = _ := by
        simp only [edgeWeight_degree]
        exact H.sum_degrees_eq_twice_card_edges
  have hlo := hbad c
  rw [heq] at hlo
  change 20 ≤ H.edgeFinset.card
  exact by omega

private theorem loss_le_twice_degree_of_cut_after_deleting (G : SimpleGraph (Fin 23))
    (v : Fin 23) (c : Fin 23 → Bool)
    (hproper : ∀ x y, G.Adj x y → x ≠ v → y ≠ v → c x ≠ c y) :
    (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * G.degree v := by
  have hpoint (x y : Fin 23) :
      (if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
        (if x = v then edgeWeight G v y else 0) + (if y = v then edgeWeight G v x else 0) := by
    by_cases hxy : G.Adj x y
    · by_cases hx : x = v
      · subst x
        by_cases hc : c v = c y <;> simp [edgeWeight, hxy, hc]
      · by_cases hy : y = v
        · subst y
          by_cases hc : c x = c v <;> simp [edgeWeight, hxy, hxy.symm, hx, hc]
        · simp [hxy, hproper x y hxy hx hy, hx, hy]
    · simp [hxy]
  have hcut := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin 23))) fun y _ => hpoint x y
  simp only [sum_add_distrib] at hcut
  rw [sum_comm (f := fun x y => if y = v then edgeWeight G v x else 0)] at hcut
  simp only [← ite_sum_zero, sum_ite_eq', mem_univ, if_true, edgeWeight_degree] at hcut
  omega

/-- A vertex of degree at least thirteen rules out a 23-vertex obstruction.
Its strictly non-neighboring vertices would have to induce the extremal
complete bipartite graph on nine vertices. -/
theorem degree_le_12_of_sparse23_obstruction (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) (v : Fin 23) :
    G.degree v ≤ 12 := by
  by_contra! hv
  let W : Finset (Fin 23) := univ.erase v \ G.neighborFinset v
  let H := G.induce (W : Set (Fin 23))
  have hmem (x : Fin 23) : x ∈ W ↔ x ≠ v ∧ ¬G.Adj v x := by
    simp [W, G.mem_neighborFinset]
  have hsub : G.neighborFinset v ⊆ univ.erase v := by
    intro x hx
    simp only [mem_erase, mem_univ, and_true]
    exact ((G.mem_neighborFinset v x).mp hx).ne.symm
  have hsize : Fintype.card ↥W = 22 - G.degree v := by
    rw [Fintype.card_coe]
    unfold W
    rw [card_sdiff_of_subset hsub, G.card_neighborFinset_eq_degree]
    simp [card_erase_of_mem (mem_univ v)]
  have hH : H.CliqueFree 3 := (G.cliqueFree_induce_iff (W : Set (Fin 23)) 3).2
    (fun s _ hs => ht s hs)
  have hHlo : 20 ≤ H.edgeFinset.card := edges_in_non_neighbors_ge G ht hbad v
  have hHhi : H.edgeFinset.card ≤ Fintype.card ↥W ^ 2 / 4 := mantel H hH
  have hcard : Fintype.card ↥W = 9 := by
    by_contra! he
    have h8 : Fintype.card ↥W ≤ 8 := by omega
    have hpow := Nat.pow_le_pow_left h8 2
    omega
  have hd : G.degree v = 13 := by omega
  have hT : H.IsTuranMaximal 2 := by
    refine ⟨hH, ?_⟩
    intro K _ hK
    have hk : K.edgeFinset.card ≤ Fintype.card ↥W ^ 2 / 4 := mantel K hK
    rw [hcard] at hk
    omega
  obtain ⟨i⟩ := (SimpleGraph.isTuranMaximal_iff_nonempty_iso_turanGraph (by decide)).mp hT
  let cw (a : ↥W) : Bool := decide ((i a).val % 2 = 0)
  have hcw (a b : ↥W) : H.Adj a b ↔ cw a ≠ cw b := by
    have hm : H.Adj a b ↔ (i a).val % 2 ≠ (i b).val % 2 :=
      i.map_rel_iff.symm
    have he : cw a = cw b ↔ (i a).val % 2 = (i b).val % 2 := by
      have hma := Nat.mod_lt (i a).val (by decide : 0 < 2)
      have hmb := Nat.mod_lt (i b).val (by decide : 0 < 2)
      by_cases ha : (i a).val % 2 = 0 <;> by_cases hb : (i b).val % 2 = 0 <;>
        simp [cw, ha, hb] <;> omega
    exact hm.trans (not_congr he).symm
  let cs (x : Fin 23) : Bool := if ∃ a : ↥W, G.Adj x a ∧ cw a = true then false else true
  have hcs (x : Fin 23) (b : ↥W) (hxb : G.Adj x b) : cs x ≠ cw b := by
    cases hcolor : cw b
    · have hn : ¬∃ a : ↥W, G.Adj x a ∧ cw a = true := by
        rintro ⟨a, hxa, ha⟩
        have hab : G.Adj (a : Fin 23) (b : Fin 23) := (hcw a b).mpr (by simp [ha, hcolor])
        exact G.isIndepSet_neighborSet_of_triangleFree ht x hxa hxb hab.ne hab
      simp only [cs, if_neg hn]
      decide
    · have hp : ∃ a : ↥W, G.Adj x a ∧ cw a = true := ⟨b, hxb, hcolor⟩
      simp only [cs, if_pos hp]
      decide
  let c (x : Fin 23) : Bool := if hx : x ∈ W then cw ⟨x, hx⟩ else cs x
  have hproper (x y : Fin 23) (hxy : G.Adj x y) (hx : x ≠ v) (hy : y ≠ v) :
      c x ≠ c y := by
    by_cases hxW : x ∈ W <;> by_cases hyW : y ∈ W
    · simpa [c, hxW, hyW] using (hcw ⟨x, hxW⟩ ⟨y, hyW⟩).mp hxy
    · simpa [c, hxW, hyW] using (hcs y ⟨x, hxW⟩ hxy.symm).symm
    · simpa [c, hxW, hyW] using hcs x ⟨y, hyW⟩ hxy
    · have hvx : G.Adj v x := by by_contra h; exact hxW ((hmem x).mpr ⟨hx, h⟩)
      have hvy : G.Adj v y := by by_contra h; exact hyW ((hmem y).mpr ⟨hy, h⟩)
      exact False.elim (G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvy hxy.ne hxy)
  have hcut := loss_le_twice_degree_of_cut_after_deleting G v c hproper
  have hbad' := hbad c
  omega

private theorem no_neighbor_cover_of_bad (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    (a b : Fin 23) (hcover : ∀ x, x ≠ a → x ≠ b → G.Adj a x ∨ G.Adj b x) : False := by
  let c (x : Fin 23) := decide (G.Adj a x)
  have hproper (x y : Fin 23) (hxy : G.Adj x y) (hx : x ≠ b) (hy : y ≠ b) :
      c x ≠ c y := by
    intro hc
    by_cases hax : G.Adj a x
    · have hay : G.Adj a y := by simpa [c, hax] using hc.symm
      exact G.isIndepSet_neighborSet_of_triangleFree ht a hax hay hxy.ne hxy
    · have hay : ¬G.Adj a y := by simpa [c, hax] using hc.symm
      have hxa : x ≠ a := fun h => hay (h ▸ hxy)
      have hya : y ≠ a := fun h => hax (h ▸ hxy.symm)
      exact G.isIndepSet_neighborSet_of_triangleFree ht b
        ((hcover x hxa hx).resolve_left hax) ((hcover y hya hy).resolve_left hay) hxy.ne hxy
  have hd := degree_le_12_of_sparse23_obstruction G ht hbad b
  have hc := loss_le_twice_degree_of_cut_after_deleting G b c hproper
  have hb := hbad c
  omega

/-- If every distinct non-edge has a common neighbor, a vertex of degree at
most two gives a two-neighborhood cover and rules out a 23-vertex obstruction. -/
theorem degree_ge_three_of_sparse23_saturated_obstruction (G : SimpleGraph (Fin 23))
    (ht : G.CliqueFree 3)
    (hcommon : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) (v : Fin 23) :
    3 ≤ G.degree v := by
  by_contra! hv
  let S := G.neighborFinset v
  have hS : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  have hcover (x : Fin 23) (hx : x ≠ v) : x ∈ S ∨ ∃ z ∈ S, G.Adj z x := by
    by_cases h : G.Adj v x
    · exact Or.inl ((G.mem_neighborFinset v x).mpr h)
    · obtain ⟨z, hzv, hzx⟩ := hcommon v x hx.symm h
      exact Or.inr ⟨z, (G.mem_neighborFinset v z).mpr hzv, hzx.symm⟩
  have hpos : 0 < S.card := by
    have hx : v + 1 ≠ v := by
      intro eq
      have h : (1 : Fin 23) = 0 := add_left_cancel (eq.trans (add_zero v).symm)
      exact (by decide : (1 : Fin 23) ≠ 0) h
    rcases hcover (v + 1) hx with h | ⟨z, hz, _⟩
    · exact card_pos.mpr ⟨_, h⟩
    · exact card_pos.mpr ⟨z, hz⟩
  obtain h1 | h2 : S.card = 1 ∨ S.card = 2 := by omega
  · obtain ⟨a, ha⟩ := card_eq_one.mp h1
    apply no_neighbor_cover_of_bad G ht hbad a v
    intro x hxa hxv
    rcases hcover x hxv with hx | ⟨z, hz, hzx⟩
    · simp [ha, hxa] at hx
    · have hza : z = a := by simpa [ha] using hz
      exact Or.inl (hza ▸ hzx)
  · obtain ⟨a, b, _, he⟩ := card_eq_two.mp h2
    apply no_neighbor_cover_of_bad G ht hbad a b
    intro x hxa hxb
    by_cases hxv : x = v
    · have ha : a ∈ S := by simp [he]
      exact Or.inl (hxv.symm ▸ ((G.mem_neighborFinset v a).mp ha).symm)
    · rcases hcover x hxv with hx | ⟨z, hz, hzx⟩
      · simp [he, hxa, hxb] at hx
      · obtain rfl | rfl : z = a ∨ z = b := by simpa [he] using hz
        · exact Or.inl hzx
        · exact Or.inr hzx

private theorem mono_count_even (G : SimpleGraph (Fin 23)) (c : Fin 23 → Bool) :
    2 ∣ (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) := by
  let H : SimpleGraph (Fin 23) := {
    Adj := fun x y => G.Adj x y ∧ c x = c y
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  refine ⟨H.edgeFinset.card, ?_⟩
  rw [H.two_mul_card_edgeFinset, card_filter, ← sum_product']
  rfl

private theorem weight_sum_in_neighborhood_union (G : SimpleGraph (Fin 23))
    {u v : Fin 23} (huv : G.Adj u v) :
    let S := G.neighborFinset u ∪ G.neighborFinset v
    2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2 := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let R := (S.erase u).erase v
  have hu : u ∈ S := mem_union_right _ ((G.mem_neighborFinset v u).mpr huv.symm)
  have hv : v ∈ S.erase u :=
    mem_erase.mpr ⟨huv.ne.symm, mem_union_left _ ((G.mem_neighborFinset u v).mpr huv)⟩
  have hS : insert u (insert v R) = S := by rw [insert_erase hv, insert_erase hu]
  have hn0 : u ∉ insert v R := by rw [insert_erase hv]; exact notMem_erase _ _
  have hn1 : v ∉ R := notMem_erase _ _
  have hsym (x y : Fin 23) : edgeWeight G x y = edgeWeight G y x := by
    simp [edgeWeight, G.adj_comm x y]
  have hdiag (x : Fin 23) : edgeWeight G x x = 0 := by simp [edgeWeight]
  have hrow (x : Fin 23) (hx : G.neighborFinset x ⊆ S) :
      (∑ y ∈ S, edgeWeight G x y) = G.degree x := by
    unfold edgeWeight
    rw [sum_boole, ← G.card_neighborFinset_eq_degree]
    simp only [Nat.cast_id]
    congr 1
    ext y
    exact ⟨fun h => (G.mem_neighborFinset x y).mpr (mem_filter.mp h).2,
      fun h => mem_filter.mpr ⟨hx h, (G.mem_neighborFinset x y).mp h⟩⟩
  have hdu := hrow u subset_union_left
  have hdv := hrow v subset_union_right
  have huve : edgeWeight G u v = 1 := by simp [edgeWeight, huv]
  have hvue : edgeWeight G v u = 1 := by rw [hsym]; exact huve
  rw [← hS, sum_insert hn0, sum_insert hn1, hdiag, huve, zero_add] at hdu
  rw [← hS, sum_insert hn0, sum_insert hn1, hdiag, hvue, zero_add] at hdv
  change 2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2
  rw [← hS]
  simp only [sum_insert hn0, sum_insert hn1, hdiag, huve, hvue, zero_add, sum_add_distrib]
  have hru : (∑ i ∈ R, edgeWeight G i u) = ∑ i ∈ R, edgeWeight G u i :=
    sum_congr rfl fun i _ => hsym i u
  have hrv : (∑ i ∈ R, edgeWeight G i v) = ∑ i ∈ R, edgeWeight G v i :=
    sum_congr rfl fun i _ => hsym i v
  omega

private theorem edge_degree_sum_le_of_bad_cut (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v + 39 ≤ G.edgeFinset.card := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let b (x : Fin 23) := decide (G.Adj u x)
  let fixed (x : Fin 23) := if x ∈ S then some (b x) else none
  let w (x y : Fin 23) : ℤ := edgeWeight G x y
  have hdiag (x) : w x x = 0 := by simp [w, edgeWeight]
  have hcut (c : Fin 23 → Bool) : (40 : ℤ) ≤ ∑ x, ∑ y, if c x = c y then w x y else 0 := by
    have hb := hbad c
    obtain ⟨d, he⟩ := mono_count_even G c
    have hmono :
        (∑ x, ∑ y, if c x = c y then w x y else 0) =
          ((∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      simp only [Nat.cast_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y <;> by_cases h : c x = c y <;> simp [w, edgeWeight, hxy, h]
    rw [hmono]
    exact_mod_cast (show 40 ≤ ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 by omega)
  have hproper (x y : Fin 23) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
      b x ≠ b y := by
    intro h
    by_cases hux : G.Adj u x
    · have huy : G.Adj u y := by simpa [b, hux] using h.symm
      exact G.isIndepSet_neighborSet_of_triangleFree ht u hux huy hxy.ne hxy
    · have huy : ¬G.Adj u y := by simpa [b, hux] using h.symm
      have hvx : G.Adj v x := (mem_union.mp hx).resolve_left
        (fun h => hux ((G.mem_neighborFinset u x).mp h)) |> (G.mem_neighborFinset v x).mp
      have hvy : G.Adj v y := (mem_union.mp hy).resolve_left
        (fun h => huy ((G.mem_neighborFinset u y).mp h)) |> (G.mem_neighborFinset v y).mp
      exact G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvy hxy.ne hxy
  have havg := Erdos23Finite.doubledExpectedWeight_bound fixed w hdiag 40 hcut
  let E := Erdos23Finite.doubledExpectedWeight fixed w
  have hpoint (x y : Fin 23) :
      E x y + (if x ∈ S then if y ∈ S then w x y else 0 else 0) = w x y := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · by_cases hxy : G.Adj x y
      · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hx, hy, hproper x y hx hy hxy]
      · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hx, hy, w, edgeWeight, hxy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hx, hy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hx, hy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, hx, hy]
  have hs := sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun x _ =>
    sum_congr (s₁ := (univ : Finset (Fin 23))) rfl fun y _ => hpoint x y
  simp only [sum_add_distrib] at hs
  simp_rw [← ite_sum_zero, ← sum_filter] at hs
  have hf : (univ.filter fun x => x ∈ S) = S := by simp
  rw [hf] at hs
  have hglobal : (∑ x, ∑ y, w x y) = (2 * G.edgeFinset.card : ℤ) := by
    simp [w, ← Nat.cast_sum, edgeWeight_degree, G.sum_degrees_eq_twice_card_edges]
  have hlocal := weight_sum_in_neighborhood_union G huv
  change 2 * (G.degree u + G.degree v) ≤ (∑ x ∈ S, ∑ y ∈ S, edgeWeight G x y) + 2 at hlocal
  change 80 ≤ ∑ x, ∑ y, E x y at havg
  rw [hglobal] at hs
  simp only [w, ← Nat.cast_sum] at hs
  omega

/-- A putative twenty-three vertex obstruction has at least forty-eight edges. -/
theorem edges_ge_48_of_sparse23_obstruction (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) :
    48 ≤ G.edgeFinset.card := by
  let m := G.edgeFinset.card
  have hp : 0 < m := by
    have h := hbad (fun _ => false)
    simp only [and_true] at h
    change 38 < ∑ x, ∑ y, edgeWeight G x y at h
    simp only [edgeWeight_degree, G.sum_degrees_eq_twice_card_edges] at h
    change 38 < 2 * m at h
    omega
  have h39 : 39 ≤ m := by
    obtain ⟨x, y, hxy⟩ : ∃ x y, G.Adj x y := by
      by_contra! hn
      have h := hbad (fun _ => false)
      simp [hn] at h
    have he := edge_degree_sum_le_of_bad_cut G ht hbad hxy
    change _ ≤ m at he
    omega
  have hterm (x y : Fin 23) :
      (G.degree x + G.degree y) * edgeWeight G x y ≤ (m - 39) * edgeWeight G x y := by
    by_cases hxy : G.Adj x y
    · have h := edge_degree_sum_le_of_bad_cut G ht hbad hxy
      simp [edgeWeight, hxy, m]
      omega
    · simp [edgeWeight, hxy]
  have hh := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin 23))) fun y _ => hterm x y
  have hleft : (∑ x, ∑ y, G.degree x * edgeWeight G x y) = ∑ x, G.degree x ^ 2 := by
    simp_rw [← mul_sum, edgeWeight_degree, pow_two]
  have hright : (∑ x, ∑ y, G.degree y * edgeWeight G x y) = ∑ x, G.degree x ^ 2 := by
    rw [sum_comm]
    simpa only [edgeWeight, G.adj_comm] using hleft
  simp only [add_mul, sum_add_distrib] at hh
  rw [hleft, hright] at hh
  simp only [← mul_sum, edgeWeight_degree, G.sum_degrees_eq_twice_card_edges] at hh
  change _ ≤ (m - 39) * (2 * m) at hh
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin 23))) (f := fun i => G.degree i)
  simp only [card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hs
  change (2 * m)^2 ≤ _ at hs
  change 48 ≤ m
  by_contra! hm
  zify [h39] at hh hs hp hm
  have hpos : 0 < (m : ℤ) * (897 - 19 * m) := mul_pos hp (by omega)
  nlinarith

/-- Fixing the two neighborhoods of an edge on opposite sides leaves only
the degree sum of their complement in the doubled expectation. -/
theorem two_neighborhood_bound23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (budget cap : ℕ) (hcap : ∀ x, G.degree x ≤ cap)
    (hbad : ∀ c : Fin 23 → Bool, 2 * budget <
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    2 * (budget + 1) ≤ cap * (23 - (G.degree u + G.degree v)) := by
  let S := G.neighborFinset u ∪ G.neighborFinset v
  let W := univ \ S
  let b (x : Fin 23) := decide (G.Adj u x)
  let fixed (x : Fin 23) := if x ∈ S then some (b x) else none
  let w (x y : Fin 23) : ℤ := edgeWeight G x y
  let E := Erdos23Finite.doubledExpectedWeight fixed w
  have hcut (c : Fin 23 → Bool) : (2 * (budget + 1) : ℤ) ≤
      ∑ x, ∑ y, if c x = c y then w x y else 0 := by
    have hb := hbad c
    obtain ⟨d, he⟩ := mono_count_even G c
    have hmono : (∑ x, ∑ y, if c x = c y then w x y else 0) =
        ((∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 : ℕ) : ℤ) := by
      simp only [Nat.cast_sum]
      refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
      by_cases hxy : G.Adj x y <;> by_cases h : c x = c y <;> simp [w, edgeWeight, hxy, h]
    rw [hmono]
    exact_mod_cast (show 2 * (budget + 1) ≤
      ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0 by omega)
  have hproper (x y : Fin 23) (hx : x ∈ S) (hy : y ∈ S) (hxy : G.Adj x y) :
      b x ≠ b y := by
    intro h
    by_cases hux : G.Adj u x
    · have huy : G.Adj u y := by simpa [b, hux] using h.symm
      exact G.isIndepSet_neighborSet_of_triangleFree ht u hux huy hxy.ne hxy
    · have huy : ¬G.Adj u y := by simpa [b, hux] using h.symm
      have hvx : G.Adj v x := (G.mem_neighborFinset v x).mp <|
        (mem_union.mp hx).resolve_left fun hu => hux ((G.mem_neighborFinset u x).mp hu)
      have hvy : G.Adj v y := (G.mem_neighborFinset v y).mp <|
        (mem_union.mp hy).resolve_left fun hu => huy ((G.mem_neighborFinset u y).mp hu)
      exact G.isIndepSet_neighborSet_of_triangleFree ht v hvx hvy hxy.ne hxy
  have hpoint (x y : Fin 23) :
      E x y ≤ (if x ∈ W then w x y else 0) + (if y ∈ W then w x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · by_cases hxy : G.Adj x y
      · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, W, hx, hy, hproper x y hx hy hxy]
      · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, W, hx, hy, w, edgeWeight, hxy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, W, hx, hy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, W, hx, hy]
    · simp [E, fixed, Erdos23Finite.doubledExpectedWeight, W, hx, hy, w]
  have hsum := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ =>
    sum_le_sum (s := (univ : Finset (Fin 23))) fun y _ => hpoint x y
  have hsymm (x y : Fin 23) : w x y = w y x := by simp [w, edgeWeight, G.adj_comm]
  have hsum₁ :
      (∑ x, ∑ y, if x ∈ W then w x y else 0) = ∑ x ∈ W, ∑ y, w x y := by
    simp only [← ite_sum_zero, ← sum_filter, filter_mem_eq_inter, univ_inter]
  have hsum₂ :
      (∑ x, ∑ y, if y ∈ W then w x y else 0) = ∑ x ∈ W, ∑ y, w x y := by
    rw [sum_comm]
    simpa only [hsymm] using hsum₁
  have hc (x : Fin 23) : (∑ y, w x y) = G.degree x := by
    simp only [w, ← Nat.cast_sum, edgeWeight_degree]
  simp only [sum_add_distrib, hsum₁, hsum₂, hc] at hsum
  have havg := Erdos23Finite.doubledExpectedWeight_bound fixed w
    (by intro x; simp [w, edgeWeight]) (2 * (budget + 1)) hcut
  have hdisjoint : Disjoint (G.neighborFinset u) (G.neighborFinset v) := by
    apply Finset.disjoint_left.2
    intro x hx hy
    have hux := (G.mem_neighborFinset u x).mp hx
    have hvx := (G.mem_neighborFinset v x).mp hy
    exact G.isIndepSet_neighborSet_of_triangleFree ht x hux.symm hvx.symm huv.ne huv
  have hcard : W.card = 23 - (G.degree u + G.degree v) := by
    rw [show W = univ \ S by rfl, card_sdiff_of_subset (subset_univ _)]
    simp [S, card_union_of_disjoint hdisjoint]
  have hdegrees : (∑ x ∈ W, (G.degree x : ℤ)) ≤ (cap * W.card : ℤ) := by
    calc
      _ ≤ ∑ _ ∈ W, (cap : ℤ) := sum_le_sum fun x _ => Int.ofNat_le.mpr (hcap x)
      _ = _ := by simp [mul_comm]
  change 2 * (2 * (budget + 1) : ℤ) ≤ ∑ x, ∑ y, E x y at havg
  rw [hcard] at hdegrees
  exact_mod_cast (show (2 * (budget + 1) : ℤ) ≤
    (cap : ℤ) * ((23 - (G.degree u + G.degree v) : ℕ) : ℤ) by omega)

theorem edge_degree_sum_le_19_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hcap : ∀ x, G.degree x ≤ 10)
    (hbad : ∀ c : Fin 23 → Bool,
      38 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 19 := by
  have h := two_neighborhood_bound23 G ht 19 10 hcap hbad huv
  omega

theorem edge_degree_sum_le_18_of_bad23 (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hcap : ∀ x, G.degree x ≤ 10)
    (hbad : ∀ c : Fin 23 → Bool,
      40 < ∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0)
    {u v : Fin 23} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 18 := by
  have h := two_neighborhood_bound23 G ht 20 10 hcap hbad huv
  omega

end Erdos23Catalogue
