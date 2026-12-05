import Erdos23N5Reduction
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

/-!
The 25-vertex case of Erdős Problem 23 for graphs with at least 117 edges.
The proof uses neighborhood cuts, degree moments, and greedy extension of a cut.
-/

open Finset SimpleGraph N5Reduction
open scoped Classical

namespace Erdos23Dense

theorem degreeOn_eq_degree (G : SimpleGraph V) (v : V) :
    degreeOn G univ v = G.degree v := by
  rw [degreeOn, ← G.card_neighborFinset_eq_degree]
  rw [SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  rfl

theorem mass_univ (G : SimpleGraph V) :
    mass G univ = 2 * G.edgeFinset.card := by
  change ∑ v, degreeOn G univ v = _
  simp only [degreeOn_eq_degree, G.sum_degrees_eq_twice_card_edges]

private theorem cut_independent (G : SimpleGraph V) (S : Finset V)
    (hind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    ∃ c, loss G c univ + 2 * (∑ x ∈ S, G.degree x) = 2 * G.edgeFinset.card := by
  classical
  let c : Col := fun x => if x ∈ S then 0 else 1
  have step (x y : V) : w G x y = mono G c x y +
      (if x ∈ S then w G x y else 0) + (if y ∈ S then w G x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S
    · simp [w, mono, c, hx, hy, hind x hx y hy]
    · simp [mono, c, hx, hy]
    · simp [mono, c, hx, hy]
    · simp [mono, c, hx, hy]
  have left : (∑ x, ∑ y, if x ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    have h (x : V) : (∑ y, w G x y) = G.degree x := degreeOn_eq_degree G x
    simp_rw [← Finset.ite_sum_zero, h, ← Finset.sum_filter]
    simp
  have right : (∑ x, ∑ y, if y ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w, G.adj_comm y x]]
    exact left
  have hmass : mass G univ = (loss G c univ) +
      (∑ x, ∑ y, if x ∈ S then w G x y else 0) +
      (∑ x, ∑ y, if y ∈ S then w G x y else 0) := by
    change (∑ x, ∑ y, w G x y) = _
    simp only [loss, total, ← sum_add_distrib]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => step x y
  rw [mass_univ, left, right] at hmass
  exact ⟨c, by omega⟩

private theorem independent_sum_le (G : SimpleGraph V) (hbad : ∀ c, 50 < loss G c univ)
    (S : Finset V) (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    (∑ x ∈ S, G.degree x) + 26 ≤ G.edgeFinset.card := by
  obtain ⟨c, hc⟩ := cut_independent G S hS
  have hh := hbad c
  have even : 2 ∣ loss G c univ := by omega
  omega

private theorem neighbor_sum_le (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) (v : V) :
    (∑ x ∈ G.neighborFinset v, G.degree x) + 26 ≤ G.edgeFinset.card := by
  refine independent_sum_le G hbad (G.neighborFinset v) ?_
  intro x hx y hy ha
  exact ht {v,x,y} (is3Clique_triple_iff.mpr ⟨
    (G.mem_neighborFinset v x).mp hx, (G.mem_neighborFinset v y).mp hy, ha⟩)

private theorem sum_neighbors_degrees (G : SimpleGraph V) :
    (∑ v, ∑ x ∈ G.neighborFinset v, G.degree x) = ∑ v, G.degree v ^ 2 := by
  classical
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply sum_congr rfl
  intro x _
  simp_rw [G.adj_comm _ x]
  simp only [← Finset.sum_filter, ← SimpleGraph.neighborFinset_eq_filter,
    sum_const, smul_eq_mul, G.card_neighborFinset_eq_degree, pow_two]

private theorem sum_sq_le (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) :
    (∑ v, G.degree v ^ 2) + 650 ≤ 25 * G.edgeFinset.card := by
  have h := sum_le_sum (s := (univ : Finset V)) (fun v _ => neighbor_sum_le G ht hbad v)
  simpa [sum_add_distrib, sum_neighbors_degrees, sum_const, nsmul_eq_mul] using h

private theorem upper_edges (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) :
    G.edgeFinset.card ≤ 123 := by
  have hs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset V)) (f := fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at hs
  have ht' := sum_sq_le G ht hbad
  let m := G.edgeFinset.card
  have h1 : (2*m)^2 ≤ 25 * ∑ v, G.degree v ^ 2 := by
    simpa [m] using hs
  have h2 : (∑ v, G.degree v ^ 2) + 650 ≤ 25*m := ht'
  by_contra! hh
  change 123 < m at hh
  have hz : (m - 124 : ℤ) * (4*m - 129) ≥ 0 := by
    apply mul_nonneg <;> omega
  zify at h1 h2 hh
  nlinarith

private theorem sum_partition_neighbors (G : SimpleGraph V) (v : V) (f : V → ℕ) :
    (∑ t ∈ G.neighborFinset v, f t) +
    (∑ t ∈ univ \ (insert v (G.neighborFinset v)), f t) + f v = ∑ t, f t := by
  classical
  have huv : v ∉ G.neighborFinset v := by simp
  have h := sum_sdiff (f := f) (subset_univ (insert v (G.neighborFinset v)))
  rw [sum_insert huv] at h
  omega

private theorem large_degree_lower_sq (G : SimpleGraph V) (v : V)
    (hs : (∑ u ∈ G.neighborFinset v, G.degree u) + 26 ≤ G.edgeFinset.card) :
    G.degree v ^ 2 + 53 * G.degree v + 38 * G.edgeFinset.card ≤
      (∑ u, G.degree u ^ 2) + 2960 := by
  classical
  let A := G.neighborFinset v
  let B := univ \ insert v A
  have hAv : v ∉ A := by simp [A]
  have hA : A.card = G.degree v := by simp [A]
  have hB : B.card + G.degree v = 24 := by
    have hB' : B.card = 25 - (A.card + 1) := by
      simp [B, Finset.card_sdiff_of_subset (Finset.subset_univ (insert v A)), hAv]
    have hbound : A.card+1 ≤ 25 := by
      simpa [hAv] using card_le_univ (s := insert v A)
    omega
  have tn (d : ℕ) : 15 * d ≤ d^2 + 56 := by
    by_cases h : d ≤ 7
    · nlinarith [mul_nonneg (show (7 : ℤ) - d ≥ 0 by omega) (show (8 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 7 ≥ 0 by omega) (show (d : ℤ) - 8 ≥ 0 by omega)]
  have tout (d : ℕ) : 23 * d ≤ d^2 + 132 := by
    by_cases h : d ≤ 11
    · nlinarith [mul_nonneg (show (11 : ℤ) - d ≥ 0 by omega) (show (12 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 11 ≥ 0 by omega) (show (d : ℤ) - 12 ≥ 0 by omega)]
  have sn := sum_le_sum (s := A) (fun u _ => tn (G.degree u))
  have so := sum_le_sum (s := B) (fun u _ => tout (G.degree u))
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, hA] at sn so
  have H1 := sum_partition_neighbors G v (fun x => G.degree x)
  have H2 := sum_partition_neighbors G v (fun u => G.degree u ^ 2)
  change (∑ u ∈ A, G.degree u) + (∑ u ∈ B, G.degree u) + G.degree v = _ at H1
  change (∑ u ∈ A, G.degree u ^ 2) + (∑ u ∈ B, G.degree u ^ 2) + G.degree v ^ 2 = _ at H2
  change (∑ u ∈ A, G.degree u) + 26 ≤ _ at hs
  rw [G.sum_degrees_eq_twice_card_edges] at H1
  omega

private theorem degree_le_11 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 118 ≤ G.edgeFinset.card) (hbad : ∀ c, 50 < loss G c univ) (v : V) :
    G.degree v ≤ 11 := by
  have hn := large_degree_lower_sq G v (neighbor_sum_le G ht hbad v)
  have hs := sum_sq_le G ht hbad
  let d := G.degree v
  let m := G.edgeFinset.card
  have h : d ^ 2 + 53*d + 13*m ≤ 2310 := by
    dsimp [d, m]
    omega
  by_contra! h'
  change 11 < d at h'
  change 118 ≤ m at hm
  have hd : 12 ≤ d := by omega
  nlinarith [Nat.pow_le_pow_left hd 2]


private theorem extend_cut (G : SimpleGraph V) (b : ℕ)
    (S : Finset V) (hcap : ∀ v, v ∉ S → G.degree v / 2 ≤ b) (c : Col) :
    ∃ c', loss G c' univ ≤ loss G c S + (2*b) * (25 - S.card) := by
  classical
  have h (W : Finset V) : ∃ c', loss G c' (S ∪ W) ≤ loss G c S + (2*b) * W.card := by
    induction W using Finset.induction_on with
    | empty => exact ⟨c, by simp⟩
    | @insert x W hx ih =>
      obtain ⟨c', hc'⟩ := ih
      rw [card_insert_of_notMem hx]
      have hu : S ∪ insert x W = insert x (S ∪ W) := by ext y; simp
      rw [hu, Nat.mul_add]
      by_cases hS : x ∈ S
      · rw [insert_eq_of_mem (mem_union_left _ hS)]
        exact ⟨c', by omega⟩
      · have hn : x ∉ S ∪ W := by simp [hS,hx]
        obtain ⟨c'', hc''⟩ :=
          reinsert G (insert x (S ∪ W)) (Finset.mem_insert_self ..) c'
        rw [erase_insert hn] at hc''
        have hd : degreeOn G (insert x (S ∪ W)) x ≤ G.degree x := by
          rw [← degreeOn_eq_degree G x]
          apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
          intros
          omega
        have hhalf := (Nat.div_le_div_right hd).trans (hcap x hS)
        exact ⟨c'', by omega⟩
  obtain ⟨d,hd⟩ := h (univ \ S)
  have hun : S ∪ (univ \ S) = univ := by rw [union_comm, sdiff_union_of_subset (subset_univ _)]
  rw [hun, card_sdiff_of_subset (subset_univ _)] at hd
  simpa using ⟨d, hd⟩

theorem neighbor_union_cut (G : SimpleGraph V) (ht : G.CliqueFree 3) (u v : V)
    (huv : G.Adj u v) :
    let S := G.neighborFinset u ∪ G.neighborFinset v
    S.card = G.degree u + G.degree v ∧ ∃ c, loss G c S = 0 := by
  classical
  let A := G.neighborFinset u
  let B := G.neighborFinset v
  have nb (a x : V) : x ∈ G.neighborFinset a ↔ G.Adj a x := G.mem_neighborFinset a x
  have hind (a : V) {x y : V} (hx : x ∈ G.neighborFinset a) (hy : y ∈ G.neighborFinset a) :
      ¬ G.Adj x y := fun h => ht {a,x,y} (is3Clique_triple_iff.mpr ⟨(nb ..).mp hx,(nb ..).mp hy,h⟩)
  have hdis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact ht {u,v,x} (is3Clique_triple_iff.mpr ⟨huv,(nb ..).mp hx,(nb ..).mp hy⟩)
  change (A ∪ B).card = _ ∧ _
  refine ⟨by simp [card_union_of_disjoint hdis, A, B], ?_⟩
  let c : Col := fun x => if x ∈ A then 0 else 1
  refine ⟨c, ?_⟩
  unfold loss total
  apply sum_eq_zero
  intro x hx
  apply sum_eq_zero
  intro y hy
  have hx' : x ∈ A ∨ x ∈ B := mem_union.mp hx
  have hy' : y ∈ A ∨ y ∈ B := mem_union.mp hy
  rcases hx' with hxA | hxB <;> rcases hy' with hyA | hyB
  · simp [mono, w, hind u hxA hyA]
  · have hyNA : y ∉ A := fun hyA => Finset.disjoint_left.mp hdis hyA hyB
    simp [mono, c, hxA, hyNA]
  · have hxNA : x ∉ A := fun hxA => Finset.disjoint_left.mp hdis hxA hxB
    simp [mono, c, hxNA, hyA]
  · simp [mono, w, hind v hxB hyB]

theorem edge_degree_sum_le_19 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) (hcap : ∀ v, G.degree v ≤ 11)
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 19 := by
  by_contra! h
  let S := G.neighborFinset u ∪ G.neighborFinset v
  obtain ⟨hS, c, hc⟩ := neighbor_union_cut G ht u v huv
  change S.card = _ at hS
  change loss G c S = 0 at hc
  obtain ⟨d,hd⟩ := extend_cut G 5 S (fun v _ => by have := hcap v; omega) c
  have := hbad d
  omega

private theorem sum_degree_high_low (G : SimpleGraph V) (D E : Finset V)
    (h : ∀ x ∈ D, ∀ y, G.Adj x y → y ∈ E) :
    (∑ x ∈ D, G.degree x) ≤ ∑ y ∈ E, G.degree y := by
  have hDE (x : V) (hx : x ∈ D) : G.degree x = ∑ y ∈ E, w G x y := by
    rw [← degreeOn_eq_degree G x]
    unfold degreeOn
    symm
    apply Finset.sum_subset (subset_univ _)
    intro y _ hy
    have hxy : ¬ G.Adj x y := fun hxy => hy (h x hx y hxy)
    simp [w, hxy]
  calc
    (∑ x ∈ D, G.degree x) = ∑ x ∈ D, ∑ y ∈ E, w G x y := sum_congr rfl hDE
    _ = ∑ y ∈ E, ∑ x ∈ D, w G y x := by
      rw [Finset.sum_comm]
      simp_rw [show ∀ x y, w G x y = w G y x by intro x y; simp [w, G.adj_comm x y]]
    _ ≤ ∑ y ∈ E, G.degree y := by
      apply sum_le_sum
      intro y _
      rw [← degreeOn_eq_degree G y]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      intros
      omega


private theorem high_degree_counts (G : SimpleGraph V)
    (hbad : ∀ c, 50 < loss G c univ) (htop : G.edgeFinset.card ≤ 123)
    (hcap : ∀ x, G.degree x ≤ 11)
    (hed : ∀ {u v : V}, G.Adj u v → G.degree u + G.degree v ≤ 19) :
    let A := univ.filter (fun x : V => 10 ≤ G.degree x)
    let C := univ.filter (fun x : V => G.degree x = 11)
    let B := univ.filter (fun x : V => G.degree x ≤ 8)
    A.card ≤ 9 ∧
      2 * G.edgeFinset.card + (∑ v ∈ B, (9 - G.degree v)) = 225 + A.card + C.card ∧
      11 * C.card ≤ 8 * (∑ v ∈ B, (9 - G.degree v)) := by
  let A := univ.filter fun x : V => 10 ≤ G.degree x
  let C := univ.filter fun x : V => G.degree x = 11
  let B := univ.filter fun x : V => G.degree x ≤ 8
  have hA (x : V) : x ∈ A ↔ 10 ≤ G.degree x := by simp [A]
  have hC (x : V) : x ∈ C ↔ G.degree x = 11 := by simp [C]
  have hB (x : V) : x ∈ B ↔ G.degree x ≤ 8 := by simp [B]
  have hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have := hA x |>.mp hx
    have := hA y |>.mp hy
    have := hed hxy
    omega
  have hAupper := independent_sum_le G hbad A hind
  have hAlower : 10 * A.card ≤ ∑ x ∈ A, G.degree x := by
    simpa [sum_const, nsmul_eq_mul, Nat.mul_comm] using
      (sum_le_sum (s := A) (fun x hx => (hA x).mp hx))
  have hAcard : A.card ≤ 9 := by omega
  have hadd (v : V) : G.degree v + (if v ∈ B then 9 - G.degree v else 0) =
      9 + (if v ∈ A then 1 else 0) + (if v ∈ C then 1 else 0) := by
    have := hcap v
    simp only [hA, hB, hC]
    split_ifs <;> omega
  have hhadd := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => hadd v)
  have hsum : 2 * G.edgeFinset.card + (∑ v ∈ B, (9 - G.degree v)) =
      225 + A.card + C.card := by
    simp only [sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul, Nat.cast_id,
      card_univ, Fintype.card_fin, G.sum_degrees_eq_twice_card_edges] at hhadd
    simp_rw [← sum_filter] at hhadd
    simpa using hhadd
  have hsub := sum_degree_high_low G C B (fun x hx y hxy => by
    have := (hC x).mp hx
    have := hed hxy
    exact (hB y).mpr (by omega))
  have hcSum : (∑ x ∈ C, G.degree x) = 11 * C.card := by
    rw [sum_congr rfl (fun x hx => (hC x).mp hx), sum_const, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm]
  rw [hcSum] at hsub
  have hBlower : (∑ x ∈ B, G.degree x) ≤ 8 * ∑ x ∈ B, (9 - G.degree x) := by
    rw [mul_sum]
    apply sum_le_sum
    intro x hx
    have := (hB x).mp hx
    omega
  exact ⟨hAcard, hsum, hsub.trans hBlower⟩

/-- A triangle-free graph on 25 vertices with at least 118 edges admits a cut
whose two sides span at most 25 edges in total. -/
theorem dense_cut_118 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 118 ≤ G.edgeFinset.card) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have htop := upper_edges G ht hbad
  have hcap := degree_le_11 G ht hm hbad
  have hed := @edge_degree_sum_le_19 G ht hbad hcap
  obtain ⟨h₁, h₂, h₃⟩ := high_degree_counts G hbad htop hcap hed
  omega


theorem degree_le_12_of_111 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 111 ≤ G.edgeFinset.card) (hbad : ∀ c, 50 < loss G c univ) (v : V) :
    G.degree v ≤ 12 := by
  let A := G.neighborFinset v
  let B := univ \ insert v A
  have hAv : v ∉ A := by simp [A]
  have hA : A.card = G.degree v := by simp [A]
  have hB : B.card + G.degree v = 24 := by
    have hB' : B.card = 25 - (A.card + 1) := by
      simp [B, Finset.card_sdiff_of_subset (Finset.subset_univ (insert v A)), hAv]
    have hbound : A.card+1 ≤ 25 := by
      simpa [hAv] using card_le_univ (s := insert v A)
    omega
  have tn (d : ℕ) : 13 * d ≤ d^2 + 42 := by
    by_cases h : d ≤ 6
    · nlinarith [mul_nonneg (show (6 : ℤ) - d ≥ 0 by omega) (show (7 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 6 ≥ 0 by omega) (show (d : ℤ) - 7 ≥ 0 by omega)]
  have tout (d : ℕ) : 23 * d ≤ d^2 + 132 := by
    by_cases h : d ≤ 11
    · nlinarith [mul_nonneg (show (11 : ℤ) - d ≥ 0 by omega) (show (12 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 11 ≥ 0 by omega) (show (d : ℤ) - 12 ≥ 0 by omega)]
  have sn := sum_le_sum (s := A) (fun u _ => tn (G.degree u))
  have so := sum_le_sum (s := B) (fun u _ => tout (G.degree u))
  simp only [← mul_sum, sum_add_distrib, sum_const, nsmul_eq_mul, Nat.cast_id, hA] at sn so
  have H1 := sum_partition_neighbors G v (fun x => G.degree x)
  have H2 := sum_partition_neighbors G v (fun u => G.degree u ^ 2)
  change (∑ u ∈ A, G.degree u) + (∑ u ∈ B, G.degree u) + G.degree v = _ at H1
  change (∑ u ∈ A, G.degree u ^ 2) + (∑ u ∈ B, G.degree u ^ 2) + G.degree v ^ 2 = _ at H2
  have hs := neighbor_sum_le G ht hbad v
  change (∑ u ∈ A, G.degree u) + 26 ≤ _ at hs
  rw [G.sum_degrees_eq_twice_card_edges] at H1
  have h := sum_sq_le G ht hbad
  have hineq : G.degree v ^ 2 + 67*G.degree v + 11*G.edgeFinset.card ≤ 2258 := by omega
  by_contra! hx
  have hh : 13^2 ≤ G.degree v^2 := Nat.pow_le_pow_left (by omega) _
  omega

theorem edge_degree_sum_le_20 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ) (hcap : ∀ v, G.degree v ≤ 13)
    {u v : V} (huv : G.Adj u v) :
    G.degree u + G.degree v ≤ 20 := by
  by_contra! h
  let S := G.neighborFinset u ∪ G.neighborFinset v
  obtain ⟨hS, c, hc⟩ := neighbor_union_cut G ht u v huv
  change S.card = _ at hS
  change loss G c S = 0 at hc
  obtain ⟨d,hd⟩ := extend_cut G 6 S (fun v _ => by have := hcap v; omega) c
  have := hbad d
  omega

private theorem twelve_degree_defects (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hbad : ∀ c, 50 < loss G c univ)
    (v : V) (dv : G.degree v = 12) :
    let A := G.neighborFinset v
    let B := univ \ insert v A
    let R := B.filter fun x => G.degree x ≤ 8
    let T := B.filter fun x => G.degree x = 12
    17 * G.edgeFinset.card + 6 * R.card + 2 * T.card ≤ 1450 + 6 * ∑ x ∈ A, G.degree x := by
  classical
  let A := G.neighborFinset v
  let B := univ \ insert v A
  let R := B.filter fun x => G.degree x ≤ 8
  let T := B.filter fun x => G.degree x = 12
  have hAv : v ∉ A := by simp [A]
  have hA : A.card = 12 := by simp [A, dv]
  have hB : B.card = 12 := by
    simp [B, card_sdiff_of_subset (subset_univ (insert v A)), hAv, hA]
  have tanA (d : ℕ) : 15*d ≤ d^2+56 := by
    by_cases h : d ≤ 7
    · nlinarith [mul_nonneg (show (7 : ℤ) - d ≥ 0 by omega) (show (8 : ℤ) - d ≥ 0 by omega)]
    · nlinarith [mul_nonneg (show (d : ℤ) - 7 ≥ 0 by omega) (show (d : ℤ) - 8 ≥ 0 by omega)]
  have tanB (d : ℕ) : 21*d+(if d ≤ 8 then 6 else 0)+(if d = 12 then 2 else 0) ≤ d^2+110 := by
    by_cases h12 : d = 12
    · subst d
      norm_num
    · by_cases h8 : d ≤ 8
      · simp only [h8, h12, if_true, if_false, add_zero]
        nlinarith [mul_nonneg (show (8 : ℤ) - d ≥ 0 by omega) (show (13 : ℤ) - d ≥ 0 by omega)]
      · simp only [h8, h12, if_false, add_zero]
        by_cases h : d ≤ 10
        · nlinarith [mul_nonneg (show (10 : ℤ) - d ≥ 0 by omega) (show (11 : ℤ) - d ≥ 0 by omega)]
        · nlinarith [mul_nonneg (show (d : ℤ) - 10 ≥ 0 by omega) (show (d : ℤ) - 11 ≥ 0 by omega)]
  have sn := sum_le_sum (s := A) (fun u _ => tanA (G.degree u))
  have sb (u : V) (hu : u ∈ B) : 21 * G.degree u +
      6 * (if G.degree u ≤ 8 then 1 else 0) + 2 * (if G.degree u = 12 then 1 else 0) ≤
      G.degree u ^ 2 + 110 := by
    have := tanB (G.degree u)
    split_ifs at * <;> omega
  have so := sum_le_sum (s := B) sb
  simp only [← mul_sum, sum_add_distrib, sum_boole, sum_const, nsmul_eq_mul,
    Nat.cast_id, hA, hB] at sn so
  change 21 * (∑ u ∈ B, G.degree u) + 6 * R.card + 2 * T.card ≤ _ at so
  have H1 := sum_partition_neighbors G v (fun x => G.degree x)
  have H2 := sum_partition_neighbors G v (fun u => G.degree u ^ 2)
  change (∑ u ∈ A, G.degree u) + (∑ u ∈ B, G.degree u) + G.degree v = _ at H1
  change (∑ u ∈ A, G.degree u ^ 2) + (∑ u ∈ B, G.degree u ^ 2) + G.degree v ^ 2 = _ at H2
  rw [G.sum_degrees_eq_twice_card_edges, dv] at H1
  rw [dv] at H2
  norm_num at H2
  have hsq := sum_sq_le G ht hbad
  change 17 * G.edgeFinset.card + 6 * R.card + 2 * T.card ≤
    1450 + 6 * ∑ x ∈ A, G.degree x
  omega

private theorem twelve_degree_cut_117 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 117) (v : V) (dv : G.degree v = 12) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have hcap := degree_le_12_of_111 G ht (by omega) hbad
  have hed := @edge_degree_sum_le_20 G ht hbad (fun x => by have := hcap x; omega)
  let A := G.neighborFinset v
  let B := univ \ insert v A
  let R := B.filter fun x => G.degree x ≤ 8
  let T := B.filter fun x => G.degree x = 12
  have hA : A.card = 12 := by simp [A, dv]
  have hSmax (x : V) (hx : x ∈ A) : G.degree x ≤ 8 := by
    have h := hed ((G.mem_neighborFinset ..).mp hx)
    omega
  have hdef := twelve_degree_defects G ht hbad v dv
  change 17 * G.edgeFinset.card + 6 * R.card + 2 * T.card ≤ 1450 + 6 * ∑ x ∈ A, G.degree x at hdef
  have hs := neighbor_sum_le G ht hbad v
  change (∑ x ∈ A, G.degree x) + 26 ≤ _ at hs
  have hAlo : 90 ≤ ∑ u ∈ A, G.degree u := by omega
  have hRT : R.card = 0 ∨ T.card = 0 := by omega
  have he : ∃ y ∈ A, G.degree y = 8 := by
    by_contra! h
    have hh := sum_le_sum (s := A) (f := fun x => G.degree x) (g := fun _ => 7) (fun x hx => by have := hSmax x hx; have := h x hx; omega)
    simp [sum_const, hA] at hh
    omega
  obtain ⟨y,hy,dy⟩ := he
  have hvy := (G.mem_neighborFinset ..).mp hy
  let U := A ∪ G.neighborFinset y
  have hth (z : V) (hz : G.degree z = 12) : z ∈ U := by
    by_cases hzv : z = v
    · subst z
      exact mem_union_right _ ((G.mem_neighborFinset ..).mpr hvy.symm)
    · have hzA : z ∉ A := by
        intro h
        have := hSmax z h
        omega
      have hzB : z ∈ B := by simp [B, hzv, hzA]
      have hzT : z ∈ T := by simp [T, hzB, hz]
      have htp : 0 < T.card := Finset.card_pos.mpr ⟨z, hzT⟩
      have hr0 : R.card = 0 := by omega
      have hsub : G.neighborFinset z ⊆ A := by
        intro w hw
        have hzw := (G.mem_neighborFinset ..).mp hw
        have hwd : G.degree w ≤ 8 := by have := hed hzw; omega
        by_contra! h
        have hwv : w ≠ v := by
          intro e
          subst w
          exact (Finset.mem_sdiff.mp hzB).2
            (mem_insert_of_mem ((G.mem_neighborFinset ..).mpr hzw.symm))
        have hwB : w ∈ B := by simp [B, hwv, h]
        have hwR : w ∈ R := by simp [R, hwB, hwd]
        exact (Finset.card_ne_zero.mpr ⟨w, hwR⟩) hr0
      have hzE := Finset.eq_of_subset_of_card_le hsub (by simp [hA, hz])
      have hyz : y ∈ G.neighborFinset z := hzE ▸ hy
      exact mem_union_right _ ((G.mem_neighborFinset ..).mpr ((G.mem_neighborFinset ..).mp hyz).symm)
  obtain ⟨hU,c,hc⟩ := neighbor_union_cut G ht v y hvy
  change U.card = _ at hU
  change loss G c U = 0 at hc
  obtain ⟨d, hd⟩ := extend_cut G 5 U (fun x hx => by
    have := hcap x
    have hf : G.degree x ≠ 12 := fun bad => hx (hth x bad)
    omega) c
  have := hbad d
  omega

noncomputable def side (S : Finset V) : Col :=
  fun v => if v ∈ S then 0 else 1

private theorem cut_formula (G : SimpleGraph V) (S : Finset V) :
    loss G (side S) univ + 2 * (∑ x ∈ S, G.degree x) =
      2 * G.edgeFinset.card + 2 * mass G S := by
  classical
  have step (x y : V) : mono G (side S) x y +
      (if x ∈ S then w G x y else 0) + (if y ∈ S then w G x y else 0) =
      w G x y + (if x ∈ S ∧ y ∈ S then 2 * w G x y else 0) := by
    by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;> simp [mono, side, hx, hy, two_mul, add_assoc]
  have left : (∑ x, ∑ y, if x ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    have h (x : V) : (∑ y, w G x y) = G.degree x := degreeOn_eq_degree G x
    simp_rw [← Finset.ite_sum_zero, h, ← Finset.sum_filter]
    simp
  have right : (∑ x, ∑ y, if y ∈ S then w G x y else 0) = ∑ x ∈ S, G.degree x := by
    rw [Finset.sum_comm]
    simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w, G.adj_comm y x]]
    exact left
  have H := sum_congr (s₁ := (univ : Finset V)) rfl
    (fun x _ => sum_congr (s₁ := (univ : Finset V)) rfl fun y _ => step x y)
  simp only [sum_add_distrib, left, right] at H
  have hs : (∑ x, ∑ y, if x ∈ S ∧ y ∈ S then 2*w G x y else 0) = 2*mass G S := by
    have p (x y : V) : (if x ∈ S ∧ y ∈ S then 2*w G x y else 0) =
      if x ∈ S then (if y ∈ S then 2*w G x y else 0) else 0 := by
      split_ifs <;> simp_all
    simp_rw [p, ← ite_sum_zero, ← sum_filter]
    simp [mass, total, mul_sum]
  rw [hs] at H
  have hmass := mass_univ G
  change (∑ x, ∑ y, w G x y) = _ at hmass
  rw [hmass] at H
  change loss G (side S) univ + _ + _ = _ at H
  omega

private theorem mass_of_independent (G : SimpleGraph V) (S : Finset V)
    (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) : mass G S = 0 := by
  unfold mass total
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy => by simp [w,hS x hx y hy]

theorem cut_switch_independent (G : SimpleGraph V) (A W : Finset V)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (hw : ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y)
    (hdis : Disjoint A W) :
    loss G (side (A ∪ W)) univ + 2 * (∑ x ∈ A, G.degree x) + 2 * (∑ x ∈ W, G.degree x) =
      2 * G.edgeFinset.card + 4 * (∑ x ∈ W, degreeOn G A x) := by
  have hmass : mass G (A ∪ W) = 2 * (∑ x ∈ W, degreeOn G A x) := by
    unfold mass total degreeOn
    simp_rw [sum_union hdis, sum_add_distrib]
    have ha0 := mass_of_independent G A ha
    have hw0 := mass_of_independent G W hw
    change (∑ x ∈ A, ∑ y ∈ A, w G x y) = 0 at ha0
    change (∑ x ∈ W, ∑ y ∈ W, w G x y) = 0 at hw0
    have hcomm : (∑ x ∈ A, ∑ y ∈ W, w G x y) = ∑ x ∈ W, ∑ y ∈ A, w G x y := by
      rw [sum_comm]
      simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w,G.adj_comm y x]]
    rw [ha0, hw0, hcomm]
    omega
  have h := cut_formula G (A ∪ W)
  rw [sum_union hdis, hmass] at h
  omega

private theorem loss_complement_eq_mass (G : SimpleGraph V) (A : Finset V)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    loss G (side A) univ = mass G (univ \ A) := by
  have hh (x y : V) : mono G (side A) x y =
      if x ∉ A then (if y ∉ A then w G x y else 0) else 0 := by
    by_cases hx : x ∈ A <;> by_cases hy : y ∈ A
    · simp [mono, side, hx, hy, w, hA x hx y hy]
    · simp [mono, side, hx, hy]
    · simp [mono, side, hx, hy]
    · simp [mono, side, hx, hy]
  unfold loss mass total
  simp_rw [hh, ← Finset.ite_sum_zero, ← Finset.sum_filter]
  have hS : univ.filter (fun x => x ∉ A) = univ \ A := by ext x; simp
  rw [hS]

theorem degreeOn_sum_of_adj_le_card (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (S : Finset V) {x y : V} (h : G.Adj x y) :
    degreeOn G S x + degreeOn G S y ≤ S.card := by
  let A := S.filter (G.Adj x)
  let B := S.filter (G.Adj y)
  have ha : A.card = degreeOn G S x := by
    simp [A,degreeOn,w]
  have hb : B.card = degreeOn G S y := by
    simp [B,degreeOn,w]
  have hd : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro z hz hw
    exact ht {x,y,z} (is3Clique_triple_iff.mpr ⟨h,
      (mem_filter.mp hz).2, (mem_filter.mp hw).2⟩)
  rw [← ha, ← hb, ← card_union_of_disjoint hd]
  apply card_le_card
  exact union_subset (filter_subset ..) (filter_subset ..)

private theorem mass_le_covered_degree (G : SimpleGraph V) (R Q : Finset V) (hQ : Q ⊆ R)
    (h : ∀ x ∈ R, ∀ y ∈ R, G.Adj x y → x ∈ Q ∨ y ∈ Q) :
    mass G R ≤ 2 * (∑ x ∈ Q, degreeOn G R x) := by
  have hterm (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) :
      w G x y ≤ (if x ∈ Q then w G x y else 0) + (if y ∈ Q then w G x y else 0) := by
    by_cases ha : G.Adj x y
    · rcases h x hx y hy ha with hxq | hyq
      · simp [hxq]
      · simp [hyq]
    · simp [w,ha]
  have H := sum_le_sum (s := R) fun x hx =>
    sum_le_sum (s := R) fun y hy => hterm x hx y hy
  have hF : R.filter (fun x => x ∈ Q) = Q := by
    ext x
    simp [and_iff_right_of_imp fun hx => hQ hx]
  have h₁ : (∑ x ∈ R, ∑ y ∈ R, if x ∈ Q then w G x y else 0) =
      ∑ x ∈ Q, degreeOn G R x := by
    simp_rw [← ite_sum_zero, ← sum_filter, hF, degreeOn]
  have h₂ : (∑ x ∈ R, ∑ y ∈ R, if y ∈ Q then w G x y else 0) =
      ∑ x ∈ Q, degreeOn G R x := by
    rw [sum_comm]
    simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w,G.adj_comm y x]]
    exact h₁
  simp only [sum_add_distrib, h₁, h₂] at H
  change mass G R ≤ _ at H
  omega

private theorem find_nonadjacent_pair (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (Q : Finset V) (hQ : 3 ≤ Q.card) :
    ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! hn
  obtain ⟨a,ha⟩ := Finset.card_pos.mp (by omega : 0 < Q.card)
  obtain ⟨b,hb,hab⟩ := exists_mem_notMem_of_card_lt_card (s := {a}) (t := Q) (by simp; omega)
  obtain ⟨c,hc,hc'⟩ := exists_mem_notMem_of_card_lt_card (s := {a,b}) (t := Q) (by
    have hcard : ({a,b} : Finset V).card ≤ 2 := Finset.card_insert_le _ _
      |>.trans (by simp)
    omega)
  simp only [mem_singleton, mem_insert, not_or] at hab hc'
  exact ht {a,b,c} (is3Clique_triple_iff.mpr ⟨
    hn a ha b hb (fun h => hab h.symm), hn a ha c hc (fun h => hc'.1 h.symm),
    hn b hb c hc (fun h => hc'.2 h.symm)⟩)

private theorem eleven_degree_cut_117 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 117) (hcap : ∀ v, G.degree v ≤ 11) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have hed := @edge_degree_sum_le_19 G ht hbad hcap
  let A := univ.filter (fun x : V => 10 ≤ G.degree x)
  let C := univ.filter (fun x : V => G.degree x = 11)
  let B := univ.filter (fun x : V => G.degree x ≤ 8)
  let R := univ \ A
  obtain ⟨hAupper, hdef, hBC⟩ := high_degree_counts G hbad (by omega) hcap hed
  change A.card ≤ 9 at hAupper
  change 2 * G.edgeFinset.card + (∑ v ∈ B, (9 - G.degree v)) = 225 + A.card + C.card at hdef
  change 11 * C.card ≤ 8 * (∑ v ∈ B, (9 - G.degree v)) at hBC
  have hAcard : A.card = 9 := by omega
  have hCzero : C.card = 0 := by omega
  have hBzero : (∑ v ∈ B, (9 - G.degree v)) = 0 := by omega
  have hCd (x : V) : G.degree x ≠ 11 := by
    intro hh
    have hCmem : x ∈ C := by simp [C, hh]
    exact (Finset.card_pos.mpr ⟨x, hCmem⟩).ne' hCzero
  have hBd (x : V) : 9 ≤ G.degree x := by
    by_contra! hl
    have hor : x ∈ B := by simp [B,show G.degree x ≤ 8 by omega]
    have hb := sum_eq_zero_iff_of_nonneg (s := B) (f := fun v => 9 - G.degree v)
       (fun _ _ => Nat.zero_le _) |>.mp hBzero x hor
    omega
  have hAd (x : V) (hx : x ∈ A) : G.degree x = 10 := by
    have ha : 10 ≤ G.degree x := (mem_filter.mp hx).2
    have := hcap x
    have := hCd x
    omega
  have hRd (x : V) (hx : x ∈ R) : G.degree x = 9 := by
    have ha : ¬ 10 ≤ G.degree x := by simpa [R,A] using hx
    have := hBd x
    omega
  have hind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y := by
    intro x hx y hy ha
    have := hed ha
    have := hAd x hx
    have := hAd y hy
    omega
  have hweight : (∑ v ∈ A, G.degree v) = 90 := by
    rw [sum_congr rfl hAd, sum_const, hAcard]
    decide
  let q := degreeOn G A
  have hcert (W : Finset V) (hs : W ⊆ R)
      (hindW : ∀ x ∈ W, ∀ y ∈ W, ¬G.Adj x y) :
      loss G (side (A ∪ W)) univ + 2 * (∑ x ∈ W, G.degree x) =
        54 + 4 * (∑ x ∈ W, q x) := by
    have hD : Disjoint A W := Finset.disjoint_sdiff.mono_right hs
    have h := cut_switch_independent G A W hind hindW hD
    change loss G (side (A ∪ W)) univ + _ + _ = _ + 4 * ∑ x ∈ W, q x at h
    rw [hweight, hm] at h
    omega
  by_cases hsmall : ∃ x ∈ R, q x ≤ 3
  · obtain ⟨x,hx,hq⟩ := hsmall
    have hw := hcert {x} (singleton_subset_iff.mpr hx) (by simp)
    simp only [sum_singleton,hRd x hx] at hw
    have := hbad (side (A ∪ {x}))
    omega
  · have hnot (v : V) (hv : v ∈ R) : 3 < q v :=
      Nat.lt_of_not_ge fun h => hsmall ⟨v, hv, h⟩
    let Q := R.filter (fun x => q x = 4)
    have hQR : Q ⊆ R := filter_subset ..
    have hcover (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
        x ∈ Q ∨ y ∈ Q := by
      have hp := degreeOn_sum_of_adj_le_card G ht A hxy
      change q x + q y ≤ A.card at hp
      rw [hAcard] at hp
      have := hnot x hx
      have := hnot y hy
      simp [Q, hx, hy]
      omega
    have hb := mass_le_covered_degree G R Q hQR hcover
    have hRmass : mass G R = 54 := by
      have hh := cut_formula G A
      rw [loss_complement_eq_mass G A hind, mass_of_independent G A hind, hm, hweight] at hh
      change mass G R + _ = _ at hh
      omega
    have hQcap : (∑ x ∈ Q, degreeOn G R x) ≤ 5 * Q.card := by
      have hh := sum_le_sum (s := Q) (f := degreeOn G R) (g := fun _ => 5) fun x hx => by
        have hsplit := sum_sdiff (f := w G x) (subset_univ A)
        change degreeOn G R x + q x = degreeOn G univ x at hsplit
        rw [degreeOn_eq_degree, hRd x (hQR hx)] at hsplit
        have hq : q x = 4 := (mem_filter.mp hx).2
        omega
      simpa [sum_const, nsmul_eq_mul, Nat.mul_comm] using hh
    have hQcard : 3 ≤ Q.card := by omega
    obtain ⟨x,hx,y,hy,hne,hnadj⟩ := find_nonadjacent_pair G ht Q hQcard
    have hW : ∀ u ∈ ({x,y} : Finset V), ∀ v ∈ ({x,y} : Finset V), ¬ G.Adj u v := by
      simp only [mem_insert,mem_singleton]
      intro u hu v hv h
      rcases hu with rfl|rfl <;> rcases hv with rfl|rfl
      · exact G.loopless.irrefl _ h
      · exact hnadj h
      · exact hnadj h.symm
      · exact G.loopless.irrefl _ h
    have hsub : ({x,y} : Finset V) ⊆ R := insert_subset_iff.mpr
      ⟨hQR hx, singleton_subset_iff.mpr (hQR hy)⟩
    have hh := hcert {x,y} hsub hW
    have hqx : q x = 4 := (mem_filter.mp hx).2
    have hqy : q y = 4 := (mem_filter.mp hy).2
    simp [sum_insert, hne, hRd x (hQR hx), hRd y (hQR hy), hqx, hqy] at hh
    have hb := hbad (side (A ∪ {x,y}))
    simp only [Finset.union_insert, Finset.union_singleton] at hb
    omega

/-- The cut bound for all triangle-free graphs on 25 vertices with at least 117 edges. -/
theorem dense_cut_117 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 117 ≤ G.edgeFinset.card) :
    ∃ c, loss G c univ ≤ 50 := by
  by_cases hlarge : 118 ≤ G.edgeFinset.card
  · exact dense_cut_118 G ht hlarge
  have he : G.edgeFinset.card = 117 := by omega
  by_cases hv : ∃ v, G.degree v = 12
  · obtain ⟨v,dv⟩ := hv
    exact twelve_degree_cut_117 G ht he v dv
  by_contra! hbad
  have hcap := degree_le_12_of_111 G ht (by omega) hbad
  have h11 (v : V) : G.degree v ≤ 11 := by
    have hh := hcap v
    by_contra! hvd
    exact hv ⟨v, by omega⟩
  obtain ⟨c,hc⟩ := eleven_degree_cut_117 G ht he h11
  exact (hbad c).not_ge hc


private theorem cut_switch_general (G : SimpleGraph V) (A W : Finset V)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hdis : Disjoint A W) :
    loss G (side (A ∪ W)) univ + 2 * (∑ x ∈ A, G.degree x) + 2 * (∑ x ∈ W, G.degree x) =
      2 * G.edgeFinset.card + 2 * mass G W + 4 * (∑ x ∈ W, degreeOn G A x) := by
  have hmass : mass G (A ∪ W) = mass G W + 2 * (∑ x ∈ W, degreeOn G A x) := by
    unfold mass total degreeOn
    simp_rw [sum_union hdis, sum_add_distrib]
    have ha0 := mass_of_independent G A ha
    change (∑ x ∈ A, ∑ y ∈ A, w G x y) = 0 at ha0
    have hcomm : (∑ x ∈ A, ∑ y ∈ W, w G x y) = ∑ x ∈ W, ∑ y ∈ A, w G x y := by
      rw [sum_comm]
      simp_rw [show ∀ x y, w G y x = w G x y by intro x y; simp [w,G.adj_comm y x]]
    rw [ha0,hcomm]
    omega
  have h := cut_formula G (A ∪ W)
  rw [sum_union hdis,hmass] at h
  omega

theorem cut_switch (G : SimpleGraph V) (A W : Finset V)
    (ha : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) (hdis : Disjoint A W) :
    loss G (side (A ∪ W)) univ + 2 * (∑ x ∈ A, G.degree x) + 2 * (∑ x ∈ W, G.degree x) =
      2 * G.edgeFinset.card + 2 * mass G W + 4 * (∑ x ∈ W, degreeOn G A x) :=
  cut_switch_general G A W ha hdis

theorem independent_triple (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (Q : Finset V) (hQ : 6 ≤ Q.card) :
    ∃ W ⊆ Q, W.card = 3 ∧ ∀ x ∈ W, ∀ y ∈ W, ¬ G.Adj x y := by
  classical
  by_cases h : ∃ x ∈ Q, 3 ≤ ((G.neighborFinset x) ∩ Q).card
  · obtain ⟨x,_,hx⟩ := h
    obtain ⟨W,hW,hc⟩ := exists_subset_card_eq hx
    refine ⟨W,hW.trans inter_subset_right,hc,?_⟩
    intro a ha b hb hab
    exact ht {x,a,b} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset x a).mp ((mem_inter.mp (hW ha)).1),
        (G.mem_neighborFinset x b).mp ((mem_inter.mp (hW hb)).1),hab⟩)
  · obtain ⟨x,hx⟩ := card_pos.mp (show 0 < Q.card by omega)
    let T := (G.neighborFinset x) ∩ Q
    let D := Q \ insert x T
    have hT : T.card ≤ 2 := by
      by_contra! h'
      exact h ⟨x,hx,by change 3 ≤ T.card; omega⟩
    have hCard := card_le_card_sdiff_add_card (s := Q) (t := insert x T)
    have hi := card_insert_le x T
    have hD : 3 ≤ D.card := by change Q.card ≤ D.card + _ at hCard; omega
    obtain ⟨a,ha,b,hb,hab,hn⟩ := find_nonadjacent_pair G ht D hD
    have han : a ≠ x ∧ ¬G.Adj x a := by
      have ha' := mem_sdiff.mp ha
      have ha1 : a ≠ x := fun h => ha'.2 (mem_insert.mpr (Or.inl h))
      have ha2 : ¬G.Adj x a := fun hh => ha'.2 (mem_insert.mpr
        (Or.inr (mem_inter.mpr ⟨(G.mem_neighborFinset x a).mpr hh,ha'.1⟩)))
      exact ⟨ha1,ha2⟩
    have hbn : b ≠ x ∧ ¬G.Adj x b := by
      have hb' := mem_sdiff.mp hb
      have hb1 : b ≠ x := fun h => hb'.2 (mem_insert.mpr (Or.inl h))
      have hb2 : ¬G.Adj x b := fun hh => hb'.2 (mem_insert.mpr
        (Or.inr (mem_inter.mpr ⟨(G.mem_neighborFinset x b).mpr hh,hb'.1⟩)))
      exact ⟨hb1,hb2⟩
    refine ⟨{x,a,b}, by simp [insert_subset_iff,hx,(mem_sdiff.mp ha).1,(mem_sdiff.mp hb).1],
      by simp [card_insert_of_notMem,hab,han.1.symm,hbn.1.symm], ?_⟩
    simp only [mem_insert,mem_singleton]
    intro u hu v hv hadj
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
    · exact G.loopless.irrefl _ hadj
    · exact han.2 hadj
    · exact hbn.2 hadj
    · exact han.2 hadj.symm
    · exact G.loopless.irrefl _ hadj
    · exact hn hadj
    · exact hbn.2 hadj.symm
    · exact hn hadj.symm
    · exact G.loopless.irrefl _ hadj

private theorem eight_high_cut_116 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 116) (hbad : ∀ c, 50 < loss G c univ)
    (A : Finset V) (ha : A.card = 8) (hAd : ∀ x ∈ A, G.degree x = 10)
    (hAi : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y)
    (t : V) (htA : t ∉ A) (htd : G.degree t = 8)
    (hRd : ∀ x ∉ A, x ≠ t → G.degree x = 9) : False := by
  classical
  let R := univ \ A
  let q := degreeOn G A
  have hRmem (x : V) : x ∈ R ↔ x ∉ A := by simp [R]
  have hRcard : R.card = 17 := by simp [R,card_sdiff_of_subset,ha]
  have htR : t ∈ R := (hRmem t).mpr htA
  have hRsmall (x : V) (hx : x ∈ R) (hne : x ≠ t) : G.degree x = 9 :=
    hRd x ((hRmem x).mp hx) hne
  have hRlow (x : V) (hx : x ∈ R) : 8 ≤ G.degree x ∧ G.degree x ≤ 9 := by
    by_cases he : x = t
    · rw [he,htd]; omega
    · simp [hRsmall x hx he]
  have hAsum : (∑ x ∈ A, G.degree x) = 80 := by
    rw [sum_congr rfl hAd,sum_const,ha]
    decide
  have qcap (x : V) : q x ≤ 8 := by
    calc
      q x ≤ ∑ _y ∈ A, 1 := sum_le_sum (fun y _ => by by_cases h : G.Adj x y <;> simp [w,h])
      _ = 8 := by simp [ha]
  have qR : (∑ y ∈ R, q y) = 80 := by
    rw [← hAsum]
    unfold q degreeOn
    rw [sum_comm]
    refine sum_congr rfl fun x hx => ?_
    simp_rw [show ∀ (y : V), w G y x = w G x y by intro y; simp [w,G.adj_comm y x]]
    have h := sum_sdiff (f := w G x) (subset_univ A)
    have he : (∑ y ∈ A, w G x y) = 0 := sum_eq_zero fun y hy => by simp [w,hAi x hx y hy]
    rw [he,add_zero] at h
    exact h.trans (degreeOn_eq_degree G x)
  have hlim (W : Finset V) (hs : W ⊆ R) :
      (∑ x ∈ W, G.degree x) ≤ 10 + mass G W + 2 * ∑ x ∈ W, q x := by
    have hd : Disjoint A W := Finset.disjoint_sdiff.mono_right hs
    have h := cut_switch_general G A W hAi hd
    change loss G (side (A ∪ W)) univ + 2 * (∑ x ∈ A, G.degree x) + 2 * (∑ x ∈ W, G.degree x) =
      2 * G.edgeFinset.card + 2 * mass G W + 4 * (∑ x ∈ W, q x) at h
    rw [hAsum,hm] at h
    have := hbad (side (A ∪ W))
    omega
  have hNbr (y : V) :
      ((G.neighborFinset y) ∩ R).card + q y = G.degree y := by
    have h := sum_sdiff (f := w G y) (subset_univ A)
    change degreeOn G R y + q y = degreeOn G univ y at h
    rw [degreeOn_eq_degree] at h
    have he : degreeOn G R y = ((G.neighborFinset y) ∩ R).card := by
      have hh : R.filter (G.Adj y) = (G.neighborFinset y) ∩ R := by
        ext x
        simp [and_comm]
      simpa [degreeOn,w] using congrArg card hh
    rwa [he] at h
  have hq_not (y : V) (hy : y ∈ R) (hyt : y ≠ t) (hq : 5 ≤ q y) : q y = 8 := by
    by_contra! hq8
    let W := G.neighborFinset y ∩ R
    have hWR : W ⊆ R := inter_subset_right
    have hI : ∀ x ∈ W, ∀ z ∈ W, ¬G.Adj x z := by
      intro x hx z hz h
      exact ht {y,x,z} (is3Clique_triple_iff.mpr
        ⟨(G.mem_neighborFinset y x).mp (mem_inter.mp hx).1,
          (G.mem_neighborFinset y z).mp (mem_inter.mp hz).1,h⟩)
    have hWcard : W.card + q y = 9 := (hNbr y).trans (hRsmall y hy hyt)
    have hterm (x : V) (hx : x ∈ W) :
        (2 * q y - 7) + 2 * q x ≤ G.degree x + if x = t then 1 else 0 := by
      have hxy := (G.mem_neighborFinset y x).mp (mem_inter.mp hx).1
      have hqxy := degreeOn_sum_of_adj_le_card G ht A hxy
      change q y + q x ≤ A.card at hqxy
      rw [ha] at hqxy
      by_cases he : x = t
      · subst x
        simp only [htd,if_true]
        omega
      · simp [he,hRsmall x (hWR hx) he]
        omega
    have hsum := sum_le_sum (s := W) hterm
    simp only [sum_add_distrib, ← mul_sum, sum_const, smul_eq_mul] at hsum
    have hI' : (∑ x ∈ W, if x = t then 1 else 0) ≤ 1 := by
      rw [Finset.sum_ite_eq']; split_ifs <;> omega
    have hb := hlim W hWR
    rw [mass_of_independent G W hI,add_zero] at hb
    have hcases : q y = 5 ∨ q y = 6 ∨ q y = 7 := by have := qcap y; omega
    rcases hcases with he | he | he
    · rw [he] at hWcard hsum
      change W.card * 3 + 2 * (∑ i ∈ W, q i) ≤
        (∑ i ∈ W, G.degree i) + ∑ i ∈ W, if i = t then 1 else 0 at hsum
      omega
    · rw [he] at hWcard hsum
      change W.card * 5 + 2 * (∑ i ∈ W, q i) ≤
        (∑ i ∈ W, G.degree i) + ∑ i ∈ W, if i = t then 1 else 0 at hsum
      omega
    · rw [he] at hWcard hsum
      change W.card * 7 + 2 * (∑ i ∈ W, q i) ≤
        (∑ i ∈ W, G.degree i) + ∑ i ∈ W, if i = t then 1 else 0 at hsum
      omega
  have hasHigh : ∃ y ∈ R, y ≠ t ∧ 5 ≤ q y := by
    by_contra! h
    have hsum : (∑ y ∈ R.erase t, q y) ≤ ∑ _y ∈ R.erase t, 4 := by
      refine sum_le_sum fun y hy => ?_
      have hj := mem_erase.mp hy
      have := h y hj.2 hj.1
      omega
    simp only [sum_const, smul_eq_mul, card_erase_of_mem htR, hRcard] at hsum
    have hsplit := sum_erase_add R q htR
    have := qcap t
    omega
  have hzero_neighbor (y : V) (hy : y ∈ R) (hyt : y ≠ t) (hyq : 5 ≤ q y) :
      ∃ x ∈ R, G.Adj y x ∧ q x = 0 := by
    have h8 := hq_not y hy hyt hyq
    have hN : ((G.neighborFinset y) ∩ R).card = 1 := by
      have h := hNbr y
      rw [h8,hRsmall y hy hyt] at h
      omega
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < ((G.neighborFinset y) ∩ R).card by omega)
    have hxy := (G.mem_neighborFinset y x).mp (mem_inter.mp hx).1
    have hqq := degreeOn_sum_of_adj_le_card G ht A hxy
    change q y+q x ≤ A.card at hqq
    exact ⟨x,(mem_inter.mp hx).2,hxy,by omega⟩
  obtain ⟨y,hyR,hyt,hyq⟩ := hasHigh
  obtain ⟨x,hxR,_,hxq⟩ := hzero_neighbor y hyR hyt hyq
  have hunique (u : V) (huR : u ∈ R) (huq : q u = 0) : u = x := by
    by_contra hne
    have hW : ({u,x} : Finset V) ⊆ R := insert_subset_iff.mpr ⟨huR,singleton_subset_iff.mpr hxR⟩
    have hh := hlim {u,x} hW
    have hhM : mass G ({u,x} : Finset V) ≤ 2 := by
      have hnot : u ∉ ({x} : Finset V) := by simp [hne]
      unfold mass total
      simp only [sum_insert hnot,sum_singleton]
      by_cases h : G.Adj u x
      · simp [w,h,h.symm]
      · have h' : ¬G.Adj x u := fun hv => h hv.symm
        simp [w,h,h']
    simp [sum_insert,hne,huq,hxq] at hh
    have := (hRlow u huR).1
    have := (hRlow x hxR).1
    omega
  let T := insert t (insert x (G.neighborFinset x))
  let P := R \ T
  have hT : T.card ≤ G.degree x + 2 := by
    have h1 := card_insert_le t (insert x (G.neighborFinset x))
    have h2 := card_insert_le x (G.neighborFinset x)
    have h3 := G.card_neighborFinset_eq_degree x
    change (insert t (insert x (G.neighborFinset x))).card ≤ G.degree x + 2
    omega
  have hP : 6 ≤ P.card := by
    have hh := card_le_card_sdiff_add_card (s := R) (t := T)
    change R.card ≤ P.card + T.card at hh
    have := (hRlow x hxR).2
    omega
  have hPinfo (u : V) (hu : u ∈ P) :
      u ∈ R ∧ u ≠ x ∧ u ≠ t ∧ ¬G.Adj x u ∧ q u ≤ 4 := by
    have hu' := mem_sdiff.mp hu
    have hux : u ≠ x := fun he => hu'.2 (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl he))))
    have hut : u ≠ t := fun he => hu'.2 (mem_insert.mpr (Or.inl he))
    have hxn : ¬G.Adj x u := fun h => hu'.2 (mem_insert.mpr (Or.inr (mem_insert.mpr
      (Or.inr ((G.mem_neighborFinset x u).mpr h)))))
    refine ⟨hu'.1,hux,hut,hxn,?_⟩
    by_contra! h
    obtain ⟨z,hz,huZ,hzq⟩ := hzero_neighbor u hu'.1 hut h
    exact hxn (hunique z hz hzq ▸ huZ.symm)
  obtain ⟨W,hWP,hWcard,hWI⟩ := independent_triple G ht P hP
  have hxW : x ∉ W := fun h => (hPinfo x (hWP h)).2.1 rfl
  have hsub : insert x W ⊆ R := insert_subset_iff.mpr ⟨hxR,fun u hu => (hPinfo u (hWP hu)).1⟩
  have hI : ∀ u ∈ insert x W, ∀ v ∈ insert x W, ¬G.Adj u v := by
    intro u hu v hv huv
    rcases mem_insert.mp hu with hu | hu <;> rcases mem_insert.mp hv with hv | hv
    · rw [hu,hv] at huv
      exact G.loopless.irrefl _ huv
    · rw [hu] at huv
      exact (hPinfo _ (hWP hv)).2.2.2.1 huv
    · rw [hv] at huv
      exact (hPinfo _ (hWP hu)).2.2.2.1 huv.symm
    · exact hWI _ hu _ hv huv
  have hfinal := hlim (insert x W) hsub
  rw [mass_of_independent G _ hI,add_zero,sum_insert hxW,sum_insert hxW,hxq,zero_add] at hfinal
  have hWdeg : (∑ u ∈ W, G.degree u) = 27 := by
    rw [sum_congr rfl (fun u hu => hRsmall u (hPinfo u (hWP hu)).1 (hPinfo u (hWP hu)).2.2.1),
      sum_const,hWcard]
    decide
  have hWq : (∑ u ∈ W, q u) ≤ 12 := by
    calc
      (∑ u ∈ W, q u) ≤ ∑ _u ∈ W, 4 := sum_le_sum (fun u hu => (hPinfo u (hWP hu)).2.2.2.2)
      _ = 12 := by simp [hWcard]
  have := (hRlow x hxR).1
  omega

/-- The 116-edge case with maximum degree eleven reduces to minimum degree nine. -/
theorem eleven_degree_cut_116 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 116) (hcap : ∀ x, G.degree x ≤ 11)
    (hmin : (∀ x, 9 ≤ G.degree x) → ∃ c, loss G c univ ≤ 50) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have hed := @edge_degree_sum_le_19 G ht hbad hcap
  let A := univ.filter (fun x : V => 10 ≤ G.degree x)
  let B := univ.filter (fun x : V => G.degree x ≤ 8)
  let C := univ.filter (fun x : V => G.degree x = 11)
  let R := univ \ A
  let D := ∑ x ∈ B, (9 - G.degree x)
  have hA (x : V) : x ∈ A ↔ 10 ≤ G.degree x := by simp [A]
  have hB (x : V) : x ∈ B ↔ G.degree x ≤ 8 := by simp [B]
  have hC (x : V) : x ∈ C ↔ G.degree x = 11 := by simp [C]
  have hR (x : V) : x ∈ R ↔ G.degree x ≤ 9 := by simp [R,A]; omega
  obtain ⟨hAu,hdef,hCB⟩ := high_degree_counts G hbad (by omega) hcap hed
  change A.card ≤ 9 at hAu
  change 2 * G.edgeFinset.card + D = 225 + A.card + C.card at hdef
  change 11 * C.card ≤ 8 * D at hCB
  have hDcap : D ≤ 7 := by omega
  have hBc : B.card ≤ D := by
    calc
      B.card = ∑ _v ∈ B, 1 := by simp
      _ ≤ D := sum_le_sum (fun x hx => by have := (hB x).mp hx; omega)
  have hCzero : C.card = 0 := by
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < C.card by omega)
    have hNd : G.neighborFinset x ⊆ B := by
      intro y hy
      have := (hC x).mp hx
      have := hed ((G.mem_neighborFinset x y).mp hy)
      exact (hB y).mpr (by omega)
    have hn := card_le_card hNd
    rw [G.card_neighborFinset_eq_degree x,(hC x).mp hx] at hn
    omega
  have hcap10 (x : V) : G.degree x ≤ 10 := by
    by_contra! h
    have hx : x ∈ C := (hC x).mpr (by have := hcap x; omega)
    have hc := card_pos.mpr ⟨x,hx⟩
    omega
  have hAd (x : V) (hx : x ∈ A) : G.degree x = 10 := by
    have := (hA x).mp hx
    have := hcap10 x
    omega
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y := by
    intro x hx y hy hxy
    have := hed hxy
    rw [hAd x hx,hAd y hy] at this
    omega
  have hcases : A.card = 7 ∨ A.card = 8 ∨ A.card = 9 := by omega
  rcases hcases with ha | ha | ha
  · have hh : ∀ x, 9 ≤ G.degree x := by
      intro x
      by_contra! h
      have hx := (hB x).mpr (by omega)
      have := card_pos.mpr ⟨x,hx⟩
      omega
    obtain ⟨c,hc⟩ := hmin hh
    exact (hbad c).not_ge hc
  · have hBc1 : B.card = 1 := by
      by_contra! hb
      have hb0 : B.card = 0 := by omega
      have hB0 := card_eq_zero.mp hb0
      have hD0 : D = 0 := by simp [D,hB0]
      omega
    obtain ⟨t,htB⟩ := card_eq_one.mp hBc1
    have htd : G.degree t = 8 := by
      have hDt : D = 9 - G.degree t := by simp [D,htB]
      omega
    refine eight_high_cut_116 G ht hm hbad A ha hAd hAi t (fun h => by
      have := (hA t).mp h
      omega) htd ?_
    intro x hx hne
    have hsmall : x ∉ B := by simp [htB,hne]
    have hbig := (hA x).not.mp hx
    have hl := (hB x).not.mp hsmall
    omega
  · have hAs : (∑ x ∈ A, G.degree x) = 90 := by
      rw [sum_congr rfl hAd,sum_const,ha]
      decide
    let q := degreeOn G A
    have hq (x : V) (hx : x ∈ R) : G.degree x ≤ 2 * q x := by
      have hdis : Disjoint A ({x} : Finset V) :=
        Finset.disjoint_sdiff.mono_right (singleton_subset_iff.mpr hx)
      have hw := cut_switch_independent G A {x} hAi (by simp) hdis
      change loss G (side (A ∪ {x})) univ + 2*(∑ x ∈ A,G.degree x) +
        2*(∑ y ∈ ({x} : Finset V), G.degree y) =
        2*G.edgeFinset.card+4*(∑ y ∈ ({x} : Finset V), q y) at hw
      rw [hAs,hm,sum_singleton,sum_singleton] at hw
      have := hbad (side (A ∪ {x}))
      omega
    have hcover (x : V) (hx : x ∈ R) (y : V) (hy : y ∈ R) (hxy : G.Adj x y) :
        x ∈ B ∨ y ∈ B := by
      by_contra! h
      have hp := degreeOn_sum_of_adj_le_card G ht A hxy
      change q x + q y ≤ A.card at hp
      have := (hB x).not.mp h.1
      have := (hB y).not.mp h.2
      have := hq x hx
      have := hq y hy
      omega
    have hBR : B ⊆ R := fun x hx => (hR x).mpr (((hB x).mp hx).trans (by decide))
    have hmass : mass G R = 52 := by
      have hh := cut_formula G A
      rw [loss_complement_eq_mass G A hAi, mass_of_independent G A hAi, hm, hAs] at hh
      change mass G R + _ = _ at hh
      omega
    have hp := mass_le_covered_degree G R B hBR hcover
    have hBd (x : V) (hx : x ∈ B) : degreeOn G R x ≤ 8 := by
      have hx' := (hB x).mp hx
      rw [← degreeOn_eq_degree G x] at hx'
      have hd : degreeOn G R x ≤ degreeOn G univ x :=
        sum_le_sum_of_subset_of_nonneg (subset_univ R) (fun _ _ _ => Nat.zero_le _)
      exact hd.trans hx'
    have hd : (∑ x ∈ B, degreeOn G R x) ≤ 8 * B.card := by
      simpa [sum_const,smul_eq_mul,Nat.mul_comm] using
        (sum_le_sum (s := B) (fun x hx => hBd x hx))
    omega

private theorem tight_missing_incidence (a r t y : ℕ) (ha : a ≤ 90)
    (hr : 261 + 3*r + t ≤ 3*a) (hy : a ≤ 84+y) (hyt : y ≤ r*t) :
    1 ≤ r ∧ 3 ≤ t ∧ y = r*t := by
  have hr' : r ≤ 3 := by omega
  have ht' : t ≤ 9 := by omega
  interval_cases r <;> interval_cases t <;> norm_num at * <;> omega

private theorem card_miss_eq_sum (G : SimpleGraph V) (S : Finset V) (x : V) :
    (S \ G.neighborFinset x).card = ∑ y ∈ S, if ¬ G.Adj x y then 1 else 0 := by
  have h : S \ G.neighborFinset x = S.filter (fun y => ¬ G.Adj x y) := by ext y; simp
  rw [h]
  exact (sum_boole (R := ℕ) (fun y => ¬G.Adj x y) S).symm

private theorem reinsert_with_degree (G : SimpleGraph V) (S : Finset V) {x : V} (hx : x ∉ S)
    (c : Col) :
    ∃ d, loss G d (insert x S) ≤ loss G c S + 2 * (G.degree x / 2) := by
  obtain ⟨d,hd⟩ := reinsert G (insert x S) (mem_insert_self x S) c
  rw [erase_insert hx] at hd
  have hb : degreeOn G (insert x S) x ≤ G.degree x := by
    rw [← degreeOn_eq_degree G x]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  exact ⟨d,hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.div_le_div_right hb)) _)⟩

/-- The 116-edge case for a graph containing a vertex of degree twelve. -/
theorem twelve_degree_cut_116 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 116) (v : V) (dv : G.degree v = 12) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have hcap := degree_le_12_of_111 G ht (by omega) hbad
  have hed := @edge_degree_sum_le_20 G ht hbad (fun x => by have := hcap x; omega)
  let A := G.neighborFinset v
  let B := univ \ insert v A
  let R := B.filter fun x => G.degree x ≤ 8
  let T := B.filter fun x => G.degree x = 12
  let Y := A.filter fun x => G.degree x = 8
  let a := ∑ x ∈ A, G.degree x
  have hA : A.card = 12 := by simp [A,dv]
  have hAdeg (x : V) (hx : x ∈ A) : G.degree x ≤ 8 := by
    have h := hed ((G.mem_neighborFinset v x).mp hx)
    omega
  have hDT := twelve_degree_defects G ht hbad v dv
  change 17 * G.edgeFinset.card + 6 * R.card + 2 * T.card ≤ 1450 + 6 * a at hDT
  have ha : a ≤ 90 := by
    have h := neighbor_sum_le G ht hbad v
    change a + 26 ≤ _ at h
    omega
  have hbud : 261 + 3 * R.card + T.card ≤ 3 * a := by omega
  have hy : a ≤ 84 + Y.card := by
    have H := sum_le_sum (s := A) (f := fun x => G.degree x) (g := fun x => 7 + (if G.degree x = 8 then 1 else 0))
            (fun x hx => by
        have := hAdeg x hx
        by_cases h : G.degree x = 8
        · simp [h]
        · simp [h]
          omega)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id,hA] at H
    exact H
  have hY : 0 < Y.card := by omega
  have hTcomp (z : V) (hz : z ∈ T) : G.neighborFinset z \ A ⊆ R := by
    intro w hw
    have hz' := mem_filter.mp hz
    have hwa := mem_sdiff.mp hw
    have hzw := (G.mem_neighborFinset z w).mp hwa.1
    have hwn : w ≠ v := by
      intro e
      subst w
      exact (mem_sdiff.mp hz'.1).2 (mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hzw.symm))
    have hwd : G.degree w ≤ 8 := by have := hed hzw; have := hz'.2; omega
    exact mem_filter.mpr ⟨by simp [B,hwn,hwa.2],hwd⟩
  have hmiss_equal (z : V) (hz : z ∈ T) :
      (A \ G.neighborFinset z).card = (G.neighborFinset z \ A).card := by
    have h₀ := card_sdiff_add_card_inter A (G.neighborFinset z)
    have h₁ := card_sdiff_add_card_inter (G.neighborFinset z) A
    rw [inter_comm (G.neighborFinset z) A, G.card_neighborFinset_eq_degree z,
      (mem_filter.mp hz).2] at h₁
    omega
  have hmiss_bound (z : V) (hz : z ∈ T) : (Y \ G.neighborFinset z).card ≤ R.card := by
    have hYA : Y ⊆ A := filter_subset ..
    have hYAz : Y \ G.neighborFinset z ⊆ A \ G.neighborFinset z := fun x hx =>
      mem_sdiff.mpr ⟨hYA (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    exact (card_le_card hYAz).trans ((hmiss_equal z hz).le.trans (card_le_card (hTcomp z hz)))
  have hexcept (y : V) (hy : y ∈ Y) (x : V) (hx : x ∉ A ∪ G.neighborFinset y)
      (hd : G.degree x = 12) : x ∈ T \ G.neighborFinset y := by
    have hyA := (mem_filter.mp hy).1
    have hvy := (G.mem_neighborFinset v y).mp hyA
    have hxv : x ≠ v := fun e => hx (mem_union_right _ (e.symm ▸ (G.mem_neighborFinset y v).mpr hvy.symm))
    have hxA : x ∉ A := fun h => hx (mem_union_left _ h)
    have hxB : x ∈ B := by simp [B,hxv,hxA]
    exact mem_sdiff.mpr ⟨mem_filter.mpr ⟨hxB,hd⟩,fun h => hx (mem_union_right _ h)⟩
  by_cases H : ∃ y ∈ Y, T ⊆ G.neighborFinset y
  · obtain ⟨y,hy,hall⟩ := H
    have hvy := (G.mem_neighborFinset v y).mp (mem_filter.mp hy).1
    let U := A ∪ G.neighborFinset y
    obtain ⟨hUc,c,hc⟩ := neighbor_union_cut G ht v y hvy
    change U.card = _ at hUc
    change loss G c U = 0 at hc
    rw [dv,(mem_filter.mp hy).2] at hUc
    obtain ⟨d,hd⟩ := extend_cut G 5 U (fun x hx => by
      have hh := hcap x
      have hne : G.degree x ≠ 12 := fun h => (mem_sdiff.mp (hexcept y hy x hx h)).2
        (hall (mem_sdiff.mp (hexcept y hy x hx h)).1)
      omega) c
    have := hbad d
    omega
  have hmiss1 (y : V) (hy : y ∈ Y) : 1 ≤ (T \ G.neighborFinset y).card := by
    by_contra! hh
    have hz : (T \ G.neighborFinset y).card = 0 := by omega
    have hset := card_eq_zero.mp hz
    apply H
    refine ⟨y,hy,?_⟩
    intro z hzT
    by_contra hnot
    have hmem : z ∈ T \ G.neighborFinset y := mem_sdiff.mpr ⟨hzT,hnot⟩
    rw [hset] at hmem
    exact notMem_empty z hmem
  have hs (z y : V) : (if ¬G.Adj z y then 1 else 0 : ℕ) =
      if ¬G.Adj y z then 1 else 0 := by simp [G.adj_comm z y]
  have hcount : (∑ z ∈ T, (Y \ G.neighborFinset z).card) =
      ∑ y ∈ Y, (T \ G.neighborFinset y).card := by
    simp_rw [card_miss_eq_sum]
    rw [sum_comm]
    exact sum_congr rfl fun y _ => sum_congr rfl fun z _ => hs z y
  have hlo : Y.card ≤ ∑ y ∈ Y, (T \ G.neighborFinset y).card := by
    simpa using (sum_le_sum (s := Y) hmiss1)
  have hhi : (∑ z ∈ T, (Y \ G.neighborFinset z).card) ≤ T.card * R.card := by
    simpa using (sum_le_sum (s := T) hmiss_bound)
  have hTprod : Y.card ≤ R.card * T.card := by rw [mul_comm]; omega
  have ⟨hr,ht',hyeq⟩ := tight_missing_incidence a R.card T.card Y.card ha hbud hy hTprod
  have hRprod : Y.card = T.card * R.card := hyeq.trans (mul_comm ..)
  have hEqZ (z : V) (hz : z ∈ T) : (Y \ G.neighborFinset z).card = R.card := by
    by_contra! hh
    have hh' : (Y \ G.neighborFinset z).card < R.card := lt_of_le_of_ne (hmiss_bound z hz) hh
    have hf := sum_lt_sum (s := T) hmiss_bound ⟨z,hz,hh'⟩
    simp at hf
    omega
  have hEqY (y : V) (hy : y ∈ Y) : (T \ G.neighborFinset y).card = 1 := by
    by_contra! hh
    have hh' : 1 < (T \ G.neighborFinset y).card := lt_of_le_of_ne (hmiss1 y hy) (Ne.symm hh)
    have hf := sum_lt_sum (s := Y) hmiss1 ⟨y,hy,hh'⟩
    simp at hf
    omega
  have hRN (z : V) (hz : z ∈ T) : R ⊆ G.neighborFinset z := by
    have hYA : Y ⊆ A := filter_subset ..
    have hss : Y \ G.neighborFinset z ⊆ A \ G.neighborFinset z := fun x hx =>
      mem_sdiff.mpr ⟨hYA (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have hle := card_le_card hss
    rw [hEqZ z hz, hmiss_equal z hz] at hle
    have he := eq_of_subset_of_card_le (hTcomp z hz) hle
    rw [← he]
    exact sdiff_subset
  obtain ⟨y,hyY⟩ := card_pos.mp hY
  obtain ⟨z,hzset⟩ := card_eq_one.mp (hEqY y hyY)
  have hzmiss : z ∈ T \ G.neighborFinset y := by simp [hzset]
  have htadj : ∃ t ∈ T, G.Adj y t := by
    by_contra! hn
    have hsub : T ⊆ T \ G.neighborFinset y := fun t ht =>
      mem_sdiff.mpr ⟨ht,fun h => hn t ht ((G.mem_neighborFinset y t).mp h)⟩
    have hcard := card_le_card hsub
    rw [hEqY y hyY] at hcard
    omega
  obtain ⟨t,htT,hyt⟩ := htadj
  have hyR (r : V) (hr : r ∈ R) : ¬G.Adj y r := by
    intro hyr
    exact ht {y,t,r} (is3Clique_triple_iff.mpr ⟨hyt,hyr,(G.mem_neighborFinset t r).mp (hRN t htT hr)⟩)
  obtain ⟨r,hrR⟩ := card_pos.mp (show 0 < R.card by omega)
  let U := A ∪ G.neighborFinset y
  have hzU : z ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (mem_sdiff.mp (mem_filter.mp (mem_sdiff.mp hzmiss).1).1).2 (mem_insert_of_mem h)
    · exact (mem_sdiff.mp hzmiss).2 h
  have hrU : r ∉ U := by
    intro h
    rcases mem_union.mp h with h | h
    · exact (mem_sdiff.mp (mem_filter.mp hrR).1).2 (mem_insert_of_mem h)
    · exact hyR r hrR ((G.mem_neighborFinset y r).mp h)
  have hzd : G.degree z = 12 := (mem_filter.mp (mem_sdiff.mp hzmiss).1).2
  have hrd : G.degree r ≤ 8 := (mem_filter.mp hrR).2
  have hrz : r ≠ z := by intro h; rw [h,hzd] at hrd; omega
  have hrU' : r ∉ insert z U := by simp [hrz,hrU]
  have hvy := (G.mem_neighborFinset v y).mp (mem_filter.mp hyY).1
  obtain ⟨hUc,c,hc⟩ := neighbor_union_cut G ht v y hvy
  change U.card = _ at hUc
  change loss G c U = 0 at hc
  rw [dv,(mem_filter.mp hyY).2] at hUc
  obtain ⟨c₁,hc₁⟩ := reinsert_with_degree G U hzU c
  obtain ⟨c₂,hc₂⟩ := reinsert_with_degree G (insert z U) hrU' c₁
  let S := insert r (insert z U)
  have hSc : S.card = 22 := by simp [S,card_insert_of_notMem hrU',card_insert_of_notMem hzU,hUc]
  have hSdeg (x : V) (hx : x ∉ S) : G.degree x / 2 ≤ 5 := by
    have hxU : x ∉ U := fun h => hx (mem_insert_of_mem (mem_insert_of_mem h))
    have hne : G.degree x ≠ 12 := by
      intro hh
      have hm := hexcept y hyY x hxU hh
      rw [hzset] at hm
      exact hx (mem_insert_of_mem (mem_insert.mpr (Or.inl (mem_singleton.mp hm))))
    have := hcap x
    omega
  obtain ⟨d,hd⟩ := extend_cut G 5 S hSdeg c₂
  have := hbad d
  change loss G c₂ S ≤ _ at hc₂
  omega

/-- All triangle-free graphs on 25 vertices with at least 116 edges have the required cut,
given the high minimum degree case. -/
theorem dense_cut_116 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : 116 ≤ G.edgeFinset.card)
    (hmin : (∀ x, 9 ≤ G.degree x) → ∃ c, loss G c univ ≤ 50) :
    ∃ c, loss G c univ ≤ 50 := by
  by_cases hlarge : 117 ≤ G.edgeFinset.card
  · exact dense_cut_117 G ht hlarge
  have he : G.edgeFinset.card = 116 := by omega
  by_cases hv : ∃ v, G.degree v = 12
  · obtain ⟨v,dv⟩ := hv
    exact twelve_degree_cut_116 G ht he v dv
  by_contra! hbad
  have hcap := degree_le_12_of_111 G ht (by omega) hbad
  have h11 (v : V) : G.degree v ≤ 11 := by
    have hh := hcap v
    by_contra! hvd
    exact hv ⟨v, by omega⟩
  obtain ⟨c,hc⟩ := eleven_degree_cut_116 G ht he h11 hmin
  exact (hbad c).not_ge hc

private theorem small_active_bound_native :
    ∀ x : Fin 5, ∀ r : Fin 5, ∀ t : Fin 15,
      505 + 6 * r.val + 2 * t.val ≤ 6 * (85 + x.val) →
      r.val * (min t.val (r.val + (89 - (85 + x.val))) + r.val) <
        (r.val + 1) * (85 + x.val - 84) := by decide +kernel

private theorem small_active_bound (a r t y : ℕ) (ha₀ : 85 ≤ a) (ha₁ : a ≤ 89)
    (hbud : 505 + 6 * r + 2 * t ≤ 6 * a) (hy : a ≤ 84 + y) :
    r * (min t (r + (89-a)) + r) < (r+1) * y := by
  let x : Fin 5 := ⟨a-85,by omega⟩
  let r' : Fin 5 := ⟨r,by omega⟩
  let t' : Fin 15 := ⟨t,by omega⟩
  have ha : 85 + x.val = a := by simp [x]; omega
  have hh := small_active_bound_native x r' t' (by
    change 505 + 6*r + 2*t ≤ 6 * (85+x.val)
    rwa [ha])
  rw [ha] at hh
  change r * (min t (r + (89-a)) + r) < (r+1) * (a-84) at hh
  exact hh.trans_le (Nat.mul_le_mul_left _ (by omega))

private theorem sum_degreeOn_comm (G : SimpleGraph V) (S T : Finset V) :
    (∑ x ∈ S, degreeOn G T x) = ∑ y ∈ T, degreeOn G S y := by
  unfold degreeOn
  rw [sum_comm]
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by simp [w,G.adj_comm x y]

private theorem degreeOn_card_neighbors (G : SimpleGraph V) (x : V) (S : Finset V) :
    degreeOn G S x = (G.neighborFinset x ∩ S).card := by
  have hh : S.filter (G.Adj x) = G.neighborFinset x ∩ S := by ext y; simp [and_comm]
  simpa [degreeOn,w] using congrArg card hh

private theorem degreeOn_subset (G : SimpleGraph V) (x : V) {S T : Finset V} (hs : S ⊆ T) :
    degreeOn G S x ≤ degreeOn G T x :=
  sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => Nat.zero_le _)

private theorem extend_cut_degree_sum (G : SimpleGraph V) (S : Finset V) (c : Col) :
    ∃ d, loss G d univ ≤ loss G c S + ∑ x ∈ univ \ S, 2 * (G.degree x / 2) := by
  classical
  have h (W : Finset V) : ∃ d, loss G d (S ∪ W) ≤
      loss G c S + ∑ x ∈ W, 2 * (G.degree x / 2) := by
    induction W using Finset.induction_on with
    | empty => exact ⟨c,by simp⟩
    | @insert x W hx ih =>
      obtain ⟨d,hd⟩ := ih
      rw [sum_insert hx,show S ∪ insert x W = insert x (S ∪ W) by ext y; simp]
      by_cases hS : x ∈ S
      · rw [insert_eq_of_mem (mem_union_left _ hS)]
        exact ⟨d,by omega⟩
      · have hn : x ∉ S ∪ W := by simp [hS,hx]
        obtain ⟨f,hf⟩ := reinsert_with_degree G (S ∪ W) hn d
        exact ⟨f,by omega⟩
  obtain ⟨d,hd⟩ := h (univ \ S)
  rw [union_comm,sdiff_union_of_subset (subset_univ _)] at hd
  exact ⟨d,hd⟩

/-- The 115-edge case with a vertex of degree twelve. -/
theorem twelve_degree_cut_115 (G : SimpleGraph V) (ht : G.CliqueFree 3)
    (hm : G.edgeFinset.card = 115) (v : V) (dv : G.degree v = 12) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! hbad
  have hcap := degree_le_12_of_111 G ht (by omega) hbad
  have hed := @edge_degree_sum_le_20 G ht hbad (fun x => by have := hcap x; omega)
  let A := G.neighborFinset v
  let B := univ \ insert v A
  let R := B.filter fun x => G.degree x ≤ 8
  let T := B.filter fun x => G.degree x = 12
  let Y := A.filter fun x => G.degree x = 8
  let R₀ := R.filter fun x => ∃ z ∈ T, G.Adj x z
  let a := ∑ x ∈ A, G.degree x
  have hA : A.card = 12 := by simp [A,dv]
  have hYA : Y ⊆ A := filter_subset ..
  have hR₀R : R₀ ⊆ R := filter_subset ..
  have hBA : B ⊆ univ \ A := fun x hx =>
    mem_sdiff.mpr ⟨mem_univ x,fun hxA => (mem_sdiff.mp hx).2 (mem_insert_of_mem hxA)⟩
  have hAi : ∀ x ∈ A, ∀ y ∈ A, ¬G.Adj x y := fun x hx y hy hxy =>
    ht {v,x,y} (is3Clique_triple_iff.mpr
      ⟨(G.mem_neighborFinset v x).mp hx,(G.mem_neighborFinset v y).mp hy,hxy⟩)
  have hAdeg (x : V) (hx : x ∈ A) : G.degree x ≤ 8 := by
    have h := hed ((G.mem_neighborFinset v x).mp hx)
    omega
  have hbud := twelve_degree_defects G ht hbad v dv
  change 17 * G.edgeFinset.card + 6 * R.card + 2 * T.card ≤ 1450 + 6 * a at hbud
  have ha₀ : 85 ≤ a := by omega
  have ha₁ : a ≤ 89 := by
    have h := neighbor_sum_le G ht hbad v
    change a + 26 ≤ _ at h
    omega
  have hy : a ≤ 84 + Y.card := by
    have H := sum_le_sum (s := A) (f := fun x => G.degree x)
      (g := fun x => 7 + (if G.degree x = 8 then 1 else 0)) (fun x hx => by
        have := hAdeg x hx
        by_cases h : G.degree x = 8
        · simp [h]
        · simp [h]
          omega)
    simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id,hA] at H
    exact H
  have hTcomp (z : V) (hz : z ∈ T) : G.neighborFinset z \ A ⊆ R₀ := by
    intro w hw
    have hz' := mem_filter.mp hz
    have hwa := mem_sdiff.mp hw
    have hzw := (G.mem_neighborFinset z w).mp hwa.1
    have hwn : w ≠ v := by
      intro e
      subst w
      exact (mem_sdiff.mp hz'.1).2 (mem_insert_of_mem ((G.mem_neighborFinset v z).mpr hzw.symm))
    have hwd : G.degree w ≤ 8 := by have := hed hzw; have := hz'.2; omega
    have hwR : w ∈ R := mem_filter.mpr ⟨by simp [B,hwn,hwa.2],hwd⟩
    exact mem_filter.mpr ⟨hwR,z,hz,hzw.symm⟩
  have hmiss_equal (z : V) (hz : z ∈ T) :
      (A \ G.neighborFinset z).card = (G.neighborFinset z \ A).card := by
    have h₀ := card_sdiff_add_card_inter A (G.neighborFinset z)
    have h₁ := card_sdiff_add_card_inter (G.neighborFinset z) A
    rw [inter_comm (G.neighborFinset z) A, G.card_neighborFinset_eq_degree z,
      (mem_filter.mp hz).2] at h₁
    omega
  have hmiss (z : V) (hz : z ∈ T) : (Y \ G.neighborFinset z).card ≤ degreeOn G R₀ z := by
    rw [degreeOn_card_neighbors]
    have h₀ : Y \ G.neighborFinset z ⊆ A \ G.neighborFinset z := fun x hx =>
      mem_sdiff.mpr ⟨hYA (mem_sdiff.mp hx).1,(mem_sdiff.mp hx).2⟩
    have h₁ : G.neighborFinset z \ A ⊆ G.neighborFinset z ∩ R₀ := fun x hx =>
      mem_inter.mpr ⟨(mem_sdiff.mp hx).1,hTcomp z hz hx⟩
    exact (card_le_card h₀).trans ((hmiss_equal z hz).le.trans (card_le_card h₁))
  have hRT (r : V) (hr : r ∈ R₀) : degreeOn G A r ≤ R₀.card := by
    obtain ⟨z,hz,hrz⟩ := (mem_filter.mp hr).2
    rw [degreeOn_card_neighbors]
    have hsub : G.neighborFinset r ∩ A ⊆ A \ G.neighborFinset z := by
      intro x hx
      have hxr := (G.mem_neighborFinset r x).mp (mem_inter.mp hx).1
      refine mem_sdiff.mpr ⟨(mem_inter.mp hx).2,?_⟩
      intro hxz
      exact ht {r,z,x} (is3Clique_triple_iff.mpr ⟨hrz,hxr,(G.mem_neighborFinset z x).mp hxz⟩)
    exact (card_le_card hsub).trans ((hmiss_equal z hz).le.trans (card_le_card (hTcomp z hz)))
  have hswitch (r : V) (hr : r ∈ R₀) :
      degreeOn G (univ \ A) r ≤ degreeOn G A r + (89-a) := by
    have hr' := hBA (mem_filter.mp (hR₀R hr)).1
    have hd : Disjoint A ({r} : Finset V) :=
      Finset.disjoint_sdiff.mono_right (singleton_subset_iff.mpr hr')
    have hcut := cut_switch_independent G A {r} hAi (by simp) hd
    change loss G (side (A ∪ {r})) univ + 2*a + 2*(∑ x ∈ ({r} : Finset V), G.degree x) =
      2*G.edgeFinset.card + 4*(∑ x ∈ ({r} : Finset V), degreeOn G A x) at hcut
    rw [hm,sum_singleton,sum_singleton] at hcut
    have hsplit := sum_sdiff (f := w G r) (subset_univ A)
    change degreeOn G (univ \ A) r + degreeOn G A r = degreeOn G univ r at hsplit
    rw [degreeOn_eq_degree] at hsplit
    have := hbad (side (A ∪ {r}))
    omega
  have hactive (r : V) (hr : r ∈ R₀) :
      degreeOn G T r + degreeOn G Y r ≤ min T.card (R₀.card + (89-a)) + R₀.card := by
    have hYT := (degreeOn_subset G r hYA).trans (hRT r hr)
    have hTT : T ⊆ univ \ A := (filter_subset ..).trans hBA
    have ht₁ := (degreeOn_subset G r hTT).trans (hswitch r hr)
    have ht₂ : degreeOn G T r ≤ T.card := by rw [degreeOn_card_neighbors]; exact card_le_card inter_subset_right
    have hrA := hRT r hr
    exact Nat.add_le_add (le_min ht₂ (ht₁.trans (by omega))) hYT
  have hpair :
      (∑ y ∈ Y, (T \ G.neighborFinset y).card) = ∑ z ∈ T, (Y \ G.neighborFinset z).card := by
    simp_rw [card_miss_eq_sum]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by simp [G.adj_comm x y]
  have htot : (∑ y ∈ Y, ((T \ G.neighborFinset y).card + degreeOn G R y)) <
      (R.card + 1) * Y.card := by
    have h₀ : (∑ z ∈ T, (Y \ G.neighborFinset z).card) ≤ ∑ r ∈ R₀, degreeOn G T r := by
      rw [← sum_degreeOn_comm G T R₀]
      exact sum_le_sum hmiss
    have h₁ : (∑ r ∈ R \ R₀, degreeOn G Y r) ≤ (R \ R₀).card * Y.card := by
      calc
        _ ≤ ∑ _r ∈ R \ R₀, Y.card := sum_le_sum fun x _ => by
          rw [degreeOn_card_neighbors]; exact card_le_card inter_subset_right
        _ = _ := by simp
    have h₂ := sum_le_sum (s := R₀) hactive
    simp only [sum_add_distrib,sum_const,smul_eq_mul] at h₂
    have h₂' : (∑ r ∈ R₀, degreeOn G T r) + (∑ r ∈ R₀, degreeOn G Y r) ≤
        R₀.card * (min T.card (R₀.card + (89-a)) + R₀.card) := by
      rw [mul_add]
      exact h₂
    have hh : 505 + 6 * R₀.card + 2 * T.card ≤ 6 * a := by
      have := card_le_card hR₀R
      omega
    have h₃ := small_active_bound a R₀.card T.card Y.card ha₀ ha₁ hh hy
    have h₄ := sum_sdiff (f := degreeOn G Y) hR₀R
    have h₅ := card_sdiff_add_card_eq_card hR₀R
    rw [sum_add_distrib,hpair,sum_degreeOn_comm G Y R,← h₄]
    calc
      _ ≤ (R \ R₀).card * Y.card +
          R₀.card * (min T.card (R₀.card + (89-a)) + R₀.card) := by omega
      _ < (R \ R₀).card * Y.card + (R₀.card + 1) * Y.card := Nat.add_lt_add_left h₃ _
      _ = _ := by rw [← add_mul,show (R \ R₀).card + (R₀.card+1) = R.card+1 by omega]
  have HY : ∃ y ∈ Y, (T \ G.neighborFinset y).card + degreeOn G R y ≤ R.card := by
    by_contra! hl
    have hh := sum_le_sum (s := Y) (f := fun _ => R.card+1)
      (g := fun y => (T \ G.neighborFinset y).card + degreeOn G R y) (fun y hy => hl y hy)
    simp only [sum_const,smul_eq_mul] at hh
    rw [mul_comm] at hh
    omega
  obtain ⟨y,hyY,hyMiss⟩ := HY
  let U := A ∪ G.neighborFinset y
  let W := univ \ U
  have hvy := (G.mem_neighborFinset v y).mp (hYA hyY)
  have hvU : v ∈ U := mem_union_right _ ((G.mem_neighborFinset y v).mpr hvy.symm)
  obtain ⟨hUc,c,hc⟩ := neighbor_union_cut G ht v y hvy
  change U.card = _ at hUc
  rw [dv,(mem_filter.mp hyY).2] at hUc
  change loss G c U = 0 at hc
  have hW : W.card = 5 := by simp [W,card_sdiff_of_subset,hUc]
  have hhigh : W.filter (fun x => G.degree x = 12) = T \ G.neighborFinset y := by
    ext x
    by_cases hxv : x = v
    · subst x
      simp [W,hvU,T,B]
    · simp [W,U,T,B,hxv,and_comm,and_assoc]
  have hlow : W.filter (fun x => G.degree x ≤ 8) = R \ G.neighborFinset y := by
    ext x
    by_cases hxv : x = v
    · subst x
      simp [W,hvU,R,B]
    · simp [W,U,R,B,hxv,and_comm,and_assoc]
  have hdelta : (T \ G.neighborFinset y).card ≤ (R \ G.neighborFinset y).card := by
    have hh := card_sdiff_add_card_inter R (G.neighborFinset y)
    rw [inter_comm R (G.neighborFinset y),← degreeOn_card_neighbors G y R] at hh
    omega
  have hp (x : V) :
      G.degree x / 2 + (if G.degree x ≤ 8 then 1 else 0) ≤ 5 + if G.degree x = 12 then 1 else 0 := by
    have := hcap x
    split_ifs <;> omega
  have hsum := sum_le_sum (s := W) (fun x _ => hp x)
  simp only [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id,hW,hhigh,hlow] at hsum
  obtain ⟨d,hd⟩ := extend_cut_degree_sum G U c
  rw [hc, ← mul_sum, zero_add] at hd
  change loss G d univ ≤ 2 * ∑ x ∈ W, (G.degree x / 2) at hd
  have := hbad d
  omega

end Erdos23Dense


