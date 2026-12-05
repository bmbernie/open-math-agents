import Erdos23Dense
import FiniteFlagRows
import FiniteTemplateCuts

/-! Adjacent pairs outside a bipartite core save one unit in the doubled cut estimate. -/

namespace Erdos23Catalogue

open Finset N5Reduction
open scoped Classical

private theorem insert_pair (G : SimpleGraph V) (S : Finset V) (c : Col) {x y : V}
    (hx : x ∉ S) (hy : y ∉ S) (edge : G.Adj x y) :
    ∃ d : Col, loss G d (insert x (insert y S)) ≤
      loss G c S + degreeOn G S x + degreeOn G S y := by
  let p := degreeOn G S x
  let q := degreeOn G S y
  have freshX : x ∉ insert y S := by simp [edge.ne, hx]
  have freshY : y ∉ insert x S := by simp [edge.ne.symm, hy]
  have dx : degreeOn G (insert x S) x = p := by simp [p, degreeOn, sum_insert hx, w]
  have dy : degreeOn G (insert y S) y = q := by simp [q, degreeOn, sum_insert hy, w]
  have dxy : degreeOn G (insert x (insert y S)) x = p + 1 := by
    rw [degreeOn, sum_insert freshX, sum_insert hy]
    simp [p, degreeOn, w, edge, add_comm]
  have dyx : degreeOn G (insert y (insert x S)) y = q + 1 := by
    rw [degreeOn, sum_insert freshY, sum_insert hx]
    simp [q, degreeOn, w, edge.symm, add_comm]
  obtain ⟨cx, firstX⟩ := reinsert G (insert x S) (mem_insert_self x S) c
  obtain ⟨cy, firstY⟩ := reinsert G (insert y S) (mem_insert_self y S) c
  obtain ⟨cxy, secondY⟩ := reinsert G (insert y (insert x S)) (mem_insert_self y _) cx
  obtain ⟨cyx, secondX⟩ := reinsert G (insert x (insert y S)) (mem_insert_self x _) cy
  rw [erase_insert hx, dx] at firstX
  rw [erase_insert hy, dy] at firstY
  rw [erase_insert freshY, dyx, insert_comm y x] at secondY
  rw [erase_insert freshX, dxy] at secondX
  change ∃ d : Col, loss G d (insert x (insert y S)) ≤ loss G c S + p + q
  by_cases h : 2 * (p / 2) + 2 * ((q + 1) / 2) ≤ p + q
  · exact ⟨cxy, by omega⟩
  · exact ⟨cyx, by omega⟩

private theorem extend_cut_mass (G : SimpleGraph V) (S : Finset V) (c : Col) :
    ∃ d : Col, 2 * loss G d univ + mass G S ≤ mass G univ + 2 * loss G c S := by
  let T := Sᶜ
  have h : ∀ W : Finset V, Disjoint S W →
      ∃ d : Col, 2 * loss G d (S ∪ W) + mass G S ≤ mass G (S ∪ W) + 2 * loss G c S := by
    intro W
    induction W using Finset.induction_on with
    | empty => exact fun _ => ⟨c, by simp [add_comm]⟩
    | insert x W fresh ih =>
      intro disjoint
      have hx : x ∉ S ∪ W := by
        have notInS : x ∉ S := fun inS => disjoint_left.mp disjoint inS (mem_insert_self x W)
        simp [notInS, fresh]
      have hW : Disjoint S W := disjoint.mono_right (subset_insert x W)
      obtain ⟨d, hd⟩ := ih hW
      obtain ⟨d', step⟩ := reinsert G (insert x (S ∪ W)) (mem_insert_self x _) d
      have hm := mass_erase G (insert x (S ∪ W)) (mem_insert_self x _)
      rw [erase_insert hx] at step hm
      refine ⟨d', ?_⟩
      have hSet : S ∪ insert x W = insert x (S ∪ W) := by ext v; simp
      rw [hSet]
      omega
  obtain ⟨d, hd⟩ := h T disjoint_compl_right
  exact ⟨d, by simpa [T] using hd⟩

/-- Extending a matching of prescribed consecutive pairs improves the ordinary
half-edge estimate by one term per pair. -/
theorem extend_cut_matching (G : SimpleGraph V) (pairs : List (V × V))
    (distinct : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (edges : ∀ p ∈ pairs, G.Adj p.1 p.2) (S : Finset V)
    (outside : ∀ p ∈ pairs, p.1 ∉ S ∧ p.2 ∉ S) (c : Col) :
    ∃ d : Col, 2 * loss G d univ + 2 * pairs.length + mass G S ≤
      mass G univ + 2 * loss G c S := by
  induction pairs generalizing S c with
  | nil => simpa using extend_cut_mass G S c
  | cons p rest ih =>
    obtain ⟨x, y⟩ := p
    have edge : G.Adj x y := edges (x, y) (List.mem_cons_self ..)
    have hx : x ∉ S := (outside (x, y) (List.mem_cons_self ..)).1
    have hy : y ∉ S := (outside (x, y) (List.mem_cons_self ..)).2
    let S' := insert x (insert y S)
    obtain ⟨c', step⟩ := insert_pair G S c hx hy edge
    have freshX : x ∉ insert y S := by simp [edge.ne, hx]
    have freshY : y ∉ S := hy
    have extendX := mass_erase G S' (mem_insert_self x (insert y S))
    have extendY := mass_erase G (insert y S) (mem_insert_self y S)
    change mass G S' = mass G (S'.erase x) + 2 * degreeOn G S' x at extendX
    rw [show S'.erase x = insert y S by exact erase_insert freshX] at extendX
    rw [erase_insert freshY] at extendY
    have degX : degreeOn G S' x = degreeOn G S x + 1 := by
      change degreeOn G (insert x (insert y S)) x = _
      rw [degreeOn, sum_insert freshX, sum_insert hy]
      simp [degreeOn, w, edge, add_comm]
    have degY : degreeOn G (insert y S) y = degreeOn G S y := by simp [degreeOn, sum_insert hy, w]
    rw [degX] at extendX
    rw [degY] at extendY
    simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.nodup_cons] at distinct
    obtain ⟨notX, notY, distinctRest⟩ := distinct
    have outRest (q : V × V) (hq : q ∈ rest) : q.1 ∉ S' ∧ q.2 ∉ S' := by
      have out₀ := outside q (List.mem_cons_of_mem _ hq)
      have fstMem : q.1 ∈ rest.flatMap fun r => [r.1, r.2] :=
        List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      have sndMem : q.2 ∈ rest.flatMap fun r => [r.1, r.2] :=
        List.mem_flatMap.mpr ⟨q, hq, by simp⟩
      have fstX : q.1 ≠ x := fun h => notX (by simp [← h, fstMem])
      have sndX : q.2 ≠ x := fun h => notX (by simp [← h, sndMem])
      have fstY : q.1 ≠ y := fun h => notY (h ▸ fstMem)
      have sndY : q.2 ≠ y := fun h => notY (h ▸ sndMem)
      simp [S', fstX, fstY, sndX, sndY, out₀]
    obtain ⟨d, done⟩ := ih distinctRest (fun q hq => edges q (List.mem_cons_of_mem _ hq)) S' outRest c'
    change loss G c' S' ≤ _ at step
    refine ⟨d, ?_⟩
    simp only [List.length_cons]
    omega

/-- A cut obstruction cannot leave too few edges outside the disjoint neighborhoods
of the endpoints of an edge when that outside graph contains a prescribed matching. -/
theorem neighborhood_matching_budget (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (lower : ∀ c : Col, 52 ≤ loss G c univ) {u v : V} (edge : G.Adj u v)
    (pairs : List (V × V)) (distinct : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (edges : ∀ p ∈ pairs, G.Adj p.1 p.2)
    (outside : ∀ p ∈ pairs,
      p.1 ∉ G.neighborFinset u ∪ G.neighborFinset v ∧ p.2 ∉ G.neighborFinset u ∪ G.neighborFinset v) :
    104 + 2 * pairs.length + mass G (G.neighborFinset u ∪ G.neighborFinset v) ≤ mass G univ := by
  obtain ⟨_, c, zero⟩ := Erdos23Dense.neighbor_union_cut G tf u v edge
  obtain ⟨d, bound⟩ := extend_cut_matching G pairs distinct edges _ outside c
  rw [zero] at bound
  have h := lower d
  omega

/-- Independent-coin expected loss improves by half an edge per witnessed
matching edge when both endpoints are among the uncolored vertices. -/
theorem expected_cut_matching_lower (G : SimpleGraph V) (threshold : ℕ)
    (lower : ∀ c : Col, threshold ≤ loss G c univ) (fixed : V → Option Bool)
    (pairs : List (V × V)) (distinct : (pairs.flatMap fun p => [p.1, p.2]).Nodup)
    (edges : ∀ p ∈ pairs, G.Adj p.1 p.2)
    (free : ∀ p ∈ pairs, fixed p.1 = none ∧ fixed p.2 = none) :
    (2 * threshold : ℤ) + 2 * pairs.length ≤
      ∑ i, ∑ j, Erdos23Finite.doubledExpectedWeight fixed (fun i j => w G i j) i j := by
  let S := (univ : Finset V).filter fun v => (fixed v).isSome
  let c (v : V) : Fin 2 := if fixed v = some true then 1 else 0
  let edgeWeight (i j : V) : ℤ := (w G i j : ℤ)
  let E := Erdos23Finite.doubledExpectedWeight fixed edgeWeight
  let restrict (f : V → V → ℤ) (i j : V) : ℤ :=
    if i ∈ S then if j ∈ S then f i j else 0 else 0
  have outside (p : V × V) (hp : p ∈ pairs) : p.1 ∉ S ∧ p.2 ∉ S := by
    obtain ⟨hx, hy⟩ := free p hp
    simp [S, hx, hy]
  obtain ⟨d, hExtend⟩ := extend_cut_matching G pairs distinct edges S outside c
  have point (i j : V) : E i j + restrict edgeWeight i j =
      edgeWeight i j + 2 * restrict (fun x y => (mono G c x y : ℤ)) i j := by
    cases hi : fixed i with
    | none => cases hj : fixed j <;> simp [E, restrict, S, Erdos23Finite.doubledExpectedWeight, hi, hj]
    | some x =>
      cases hj : fixed j with
      | none => simp [E, restrict, S, Erdos23Finite.doubledExpectedWeight, hi, hj]
      | some y =>
        cases x <;> cases y <;>
          simp [E, restrict, S, Erdos23Finite.doubledExpectedWeight, hi, hj, c, mono, edgeWeight] <;>
          ring
  have sumRestrict (f : V → V → ℤ) : (∑ i, ∑ j, restrict f i j) = ∑ i ∈ S, ∑ j ∈ S, f i j := by
    simp only [restrict]
    simp_rw [← ite_sum_zero, ← sum_filter]
    simp
  have sumPoint := sum_congr (s₁ := (univ : Finset V)) rfl fun i _ =>
    sum_congr (s₁ := (univ : Finset V)) rfl fun j _ => point i j
  simp only [sum_add_distrib, ← mul_sum] at sumPoint
  rw [sumRestrict, sumRestrict] at sumPoint
  have identity : (∑ i, ∑ j, E i j) + (mass G S : ℤ) =
      (mass G univ : ℤ) + 2 * loss G c S := by
    simpa only [mass, total, loss, Nat.cast_sum, edgeWeight] using sumPoint
  have lowerInt : (threshold : ℤ) ≤ loss G d univ := by exact_mod_cast lower d
  have extendInt : 2 * (loss G d univ : ℤ) + 2 * pairs.length + mass G S ≤
      (mass G univ : ℤ) + 2 * loss G c S := by exact_mod_cast hExtend
  change _ ≤ ∑ i, ∑ j, E i j
  linarith

/-- Greedily taking an edge removes at most seventeen edges from a graph of
maximum degree nine. The mass uses the ordered-edge convention. -/
theorem exists_matching_of_mass (G : SimpleGraph V) (cap : ∀ v, G.degree v ≤ 9)
    (T : Finset V) : ∃ pairs : List (V × V),
      (pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
      (∀ p ∈ pairs, p.1 ∈ T ∧ p.2 ∈ T ∧ G.Adj p.1 p.2) ∧ mass G T ≤ 34 * pairs.length := by
  have auxiliary (b : ℕ) (R : Finset V) (hb : R.card = b) : ∃ pairs : List (V × V),
      (pairs.flatMap fun p => [p.1, p.2]).Nodup ∧
      (∀ p ∈ pairs, p.1 ∈ R ∧ p.2 ∈ R ∧ G.Adj p.1 p.2) ∧ mass G R ≤ 34 * pairs.length := by
    induction b using Nat.strong_induction_on generalizing R with
    | h b ih =>
      by_cases noEdge : ∀ x ∈ R, ∀ y ∈ R, ¬ G.Adj x y
      · have zero : mass G R = 0 := by
          unfold mass total
          exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [w, noEdge x hx y hy]
        exact ⟨[], by simp [zero]⟩
      push Not at noEdge
      obtain ⟨x, hx, y, hy, edge⟩ := noEdge
      let S := R.erase x
      let U := S.erase y
      have hyS : y ∈ S := mem_erase.mpr ⟨edge.ne.symm, hy⟩
      have small : U.card < b := by
        calc
          U.card ≤ S.card := card_le_card (erase_subset _ _)
          _ < R.card := card_erase_lt_of_mem hx
          _ = b := hb
      obtain ⟨rest, hDistinct, hRest, hMass⟩ := ih U.card small U rfl
      have capX : degreeOn G R x ≤ 9 := by
        exact (sum_le_sum_of_subset (subset_univ R)).trans ((degreeOn_univ G x).trans_le (cap x))
      have eraseY : degreeOn G S y + 1 = degreeOn G R y := by
        simpa [S, degreeOn, w, edge.symm] using sum_erase_add R (w G y) hx
      have capY : degreeOn G S y ≤ 8 := by
        have hcap : degreeOn G R y ≤ 9 :=
          (sum_le_sum_of_subset (subset_univ R)).trans ((degreeOn_univ G y).trans_le (cap y))
        omega
      have splitX : mass G R = mass G S + 2 * degreeOn G R x := mass_erase G R hx
      have splitY : mass G S = mass G U + 2 * degreeOn G S y := mass_erase G S hyS
      have notX : x ∉ rest.flatMap (fun p => [p.1, p.2]) := by
        intro h
        obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp h
        obtain ⟨a, b, _⟩ := hRest p hp
        have absent : x ∉ U := by simp [U, S, edge.ne]
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx'
        rcases hx' with h | h
        · exact absent (h.symm ▸ a)
        · exact absent (h.symm ▸ b)
      have notY : y ∉ rest.flatMap (fun p => [p.1, p.2]) := by
        intro h
        obtain ⟨p, hp, hy'⟩ := List.mem_flatMap.mp h
        obtain ⟨a, b, _⟩ := hRest p hp
        have absent : y ∉ U := notMem_erase _ _
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hy'
        rcases hy' with h | h
        · exact absent (h.symm ▸ a)
        · exact absent (h.symm ▸ b)
      refine ⟨(x, y) :: rest, ?_, ?_, ?_⟩
      · simp [edge.ne, notX, notY, hDistinct]
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | hp
        · exact ⟨hx, hy, edge⟩
        · obtain ⟨h₁, h₂, h₃⟩ := hRest p hp
          exact ⟨mem_of_mem_erase (mem_of_mem_erase h₁), mem_of_mem_erase (mem_of_mem_erase h₂), h₃⟩
      · simp only [List.length_cons]
        omega
  exact auxiliary T.card T rfl

/-- Cut inequality strengthened by the mass induced on all uncolored vertices. -/
theorem expected_cut_free_mass_lower (G : SimpleGraph V) (cap : ∀ v, G.degree v ≤ 9)
    (threshold : ℕ) (lower : ∀ c : Col, threshold ≤ loss G c univ) (fixed : V → Option Bool) :
    34 * (threshold : ℤ) + (mass G (univ.filter fun v => fixed v = none) : ℤ) ≤
      17 * ∑ i, ∑ j, Erdos23Finite.doubledExpectedWeight fixed (fun i j => w G i j) i j := by
  let U := (univ : Finset V).filter fun v => fixed v = none
  obtain ⟨pairs, hd, edges, hMass⟩ := exists_matching_of_mass G cap U
  have h := expected_cut_matching_lower G threshold lower fixed pairs hd
    (fun p hp => (edges p hp).2.2)
    (fun p hp => ⟨(mem_filter.mp (edges p hp).1).2, (mem_filter.mp (edges p hp).2.1).2⟩)
  have castMass : (mass G U : ℤ) ≤ 34 * pairs.length := by exact_mod_cast hMass
  change 34 * (threshold : ℤ) + (mass G U : ℤ) ≤ _
  linarith

/-- Any partial coloring can be extended by paying the individual full-degree
reinsertion bounds. Here losses count ordered edges. -/
theorem cut_floor_lower (G : SimpleGraph V) (threshold : ℕ) (lower : ∀ c : Col, threshold ≤ loss G c univ)
    (excluded : Finset V) (c : Col) :
    threshold ≤ loss G c excludedᶜ + 2 * ∑ x ∈ excluded, G.degree x / 2 := by
  induction excluded using Finset.induction_on generalizing c with
  | empty => simpa using lower c
  | insert x U fresh ih =>
    have hx : x ∈ Uᶜ := mem_compl.mpr fresh
    obtain ⟨d, extend⟩ := reinsert G Uᶜ hx c
    have hdeg : degreeOn G Uᶜ x ≤ G.degree x :=
      (sum_le_sum_of_subset (subset_univ _)).trans (degreeOn_univ G x).le
    have hfloor : degreeOn G Uᶜ x / 2 ≤ G.degree x / 2 := Nat.div_le_div_right hdeg
    have bound := ih d
    rw [compl_insert, sum_insert fresh]
    omega

/-- Reinserting the vertices outside the two neighborhoods of an edge requires
enough floor-degree budget to permit an obstruction. -/
theorem neighborhood_floor_lower (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (threshold : ℕ) (lower : ∀ c : Col, threshold ≤ loss G c univ) {u v : V} (edge : G.Adj u v) :
    threshold ≤ 2 * ∑ x ∈ (G.neighborFinset u ∪ G.neighborFinset v)ᶜ, G.degree x / 2 := by
  obtain ⟨_, c, zero⟩ := Erdos23Dense.neighbor_union_cut G tf u v edge
  have h := cut_floor_lower G threshold lower (G.neighborFinset u ∪ G.neighborFinset v)ᶜ c
  simpa only [compl_compl, zero, zero_add] using h

/-- Any exact scaled upper polynomial for the vertex reinsertion costs can be
used as an ambient inequality around the endpoints of an edge. -/
theorem neighborhood_floor_majorant (G : SimpleGraph V) (tf : G.CliqueFree 3)
    (threshold scale : ℕ) (lower : ∀ c : Col, threshold ≤ loss G c univ) {u v : V} (edge : G.Adj u v)
    (poly : ℕ → ℤ) (majorant : ∀ x, (scale : ℤ) * (G.degree x / 2 : ℕ) ≤ poly (G.degree x)) :
    (scale : ℤ) * threshold ≤
      2 * ∑ x ∈ (G.neighborFinset u ∪ G.neighborFinset v)ᶜ, poly (G.degree x) := by
  have h := neighborhood_floor_lower G tf threshold lower edge
  let S := (G.neighborFinset u ∪ G.neighborFinset v)ᶜ
  have hInt : (threshold : ℤ) ≤ 2 * ∑ x ∈ S, (G.degree x / 2 : ℕ) := by
    exact_mod_cast h
  have hScaled := mul_le_mul_of_nonneg_left hInt (Int.natCast_nonneg scale)
  have hSum : (scale : ℤ) * ∑ x ∈ S, (G.degree x / 2 : ℕ) ≤ ∑ x ∈ S, poly (G.degree x) := by
    rw [Nat.cast_sum, mul_sum]
    exact sum_le_sum fun x _ => majorant x
  change _ ≤ 2 * ∑ x ∈ S, poly (G.degree x)
  nlinarith

end Erdos23Catalogue
