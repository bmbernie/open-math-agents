import IndependentCut
import ProfileCertificate
import Mathlib.Combinatorics.SimpleGraph.Extremal.Turan

/-! Connect the profile certificate to the edges and cuts of the original graph. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

private theorem mass_eq (G : SimpleGraph V) :
    mass G univ = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, mass, total, ← Finset.sum_product']
  rfl

private theorem degreeOn_eq (G : SimpleGraph V) (x : V) :
    degreeOn G univ x = G.degree x := by
  simp [degreeOn, w, SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]

private theorem mass_union_independent (G : SimpleGraph V) {S T : Finset V}
    (hdis : Disjoint S T) (hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    mass G (S ∪ T) = mass G T + 2 * ∑ x ∈ S, degreeOn G T x := by
  have hz : (∑ x ∈ S, ∑ y ∈ S, w G x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [w, hs x hx y hy]
  have hc : (∑ x ∈ T, ∑ y ∈ S, w G x y) = ∑ x ∈ S, ∑ y ∈ T, w G x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [w, G.adj_comm]
  simp only [mass, total, degreeOn, sum_union hdis, sum_add_distrib, hz, hc, zero_add]
  omega

private theorem weight_sum_equiv {t : ℕ} (W : Finset V) (e : Fin t ≃ ↥W) (a : V → ℕ) :
    (∑ i : Fin t, a (e i)) = ∑ x ∈ W, a x :=
  (e.sum_comp (fun x => a x)).trans (sum_coe_sort W a)

private theorem noTriangle (G : SimpleGraph V) (ht : G.CliqueFree 3) {v x y : V}
    (vx : G.Adj v x) (vy : G.Adj v y) : ¬ G.Adj x y := by
  intro xy
  exact ht {v, x, y} (is3Clique_triple_iff.mpr ⟨vx, vy, xy⟩)

set_option maxHeartbeats 1500000 in
theorem cut_of_verified_residual {t d lo hi : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = 25)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t 26 masks)
    (verified : ∀ word ∈ masks, ∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
      Erdos23Profile.verifies lo hi d 26 word rows lower) :
    ∃ c, loss G c univ ≤ 50 := by
  classical
  by_contra! bad
  let S := G.neighborFinset v
  let T : Finset V := univ \ S
  let W := T.erase v
  have cardS : S.card = d := hv
  have vT : v ∈ T := by simp [T, S]
  have vnot : v ∉ S := by simp [S]
  have disjoint : Disjoint S T :=
    Finset.disjoint_left.2 (fun _ hS hT => (mem_sdiff.1 hT).2 hS)
  have union : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have cardW : W.card = t := by
    rw [show W = T.erase v by rfl, card_erase_of_mem vT]
    change (univ \ S).card - 1 = t
    rw [card_sdiff_of_subset (subset_univ S), cardS]
    simp only [card_univ, Fintype.card_fin, V]
    omega
  have independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v x := by simpa [S] using hx
    have hvy : G.Adj v y := by simpa [S] using hy
    exact noTriangle G ht hvx hvy hxy
  have isolated : ∀ x ∈ T, ¬ G.Adj v x := by
    intro x hx h
    exact (Finset.mem_sdiff.1 hx).2 (by simpa [S] using h)
  have lossT (c : Col) : loss G c T = loss G c W := by
    have hd : ∀ x : V, mono G c x x = 0 := by simp [mono, w]
    have hs : ∀ x y : V, mono G c x y = mono G c y x := by
      intro x y
      simp [mono, eq_comm (a := c x), w, G.adj_comm]
    change total (mono G c) T = _
    rw [decompose _ hs hd T vT]
    have hz : (∑ j ∈ W, mono G c v j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [mono, w, isolated j (mem_of_mem_erase hj)]
    change loss G c W + 2 * (∑ j ∈ W, mono G c v j) = _
    simp [hz]
  have monoZero : mono G (fun _ => 0) = w G := by
    funext x y
    simp [mono]
  have massT : mass G T = mass G W := by
    simpa only [loss, mass, monoZero] using lossT (fun _ => 0)
  let e₀ : Fin t ≃ ↥W := (Finset.equivFinOfCardEq cardW).symm
  let A : Erdos23Enumeration.AdjMatrix t := fun i j => decide (G.Adj (e₀ i) (e₀ j))
  have ha : Erdos23Enumeration.orderedEdges A = mass G W := by
    unfold Erdos23Enumeration.orderedEdges Erdos23Enumeration.degree mass total
    simp only [A, decide_eq_true_eq]
    change (∑ i : Fin t, ∑ j : Fin t, w G (e₀ i) (e₀ j)) = _
    have inner (i : Fin t) := weight_sum_equiv W e₀ (w G (e₀ i))
    simp_rw [inner]
    exact weight_sum_equiv W e₀ (fun x => ∑ y ∈ W, w G x y)
  have asym : Erdos23Enumeration.Symmetric A := by
    intro i j
    change decide (G.Adj (e₀ i) (e₀ j)) = decide (G.Adj (e₀ j) (e₀ i))
    simp only [G.adj_comm (e₀ i) (e₀ j)]
  have aloop : Erdos23Enumeration.Loopless A := by
    intro i
    simp [A]
  have lowCore : 52 ≤ Erdos23Enumeration.orderedEdges A := by
    obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S T disjoint independent (fun _ => 0)
    rw [union] at hf
    have hEq : loss G f univ = mass G W := by
      have zeroLoss : loss G (fun _ => 0) T = mass G T := by
        unfold loss mass
        rw [monoZero]
      rw [zeroLoss, massT] at hf
      simpa [colorDegree] using hf
    have h := bad f
    obtain ⟨q, even⟩ := Erdos23Enumeration.even_orderedEdges A asym aloop
    omega
  obtain ⟨word, hmem, _, p, hmatrix⟩ := coverage A asym aloop
    (fun i j k => by
      simp only [A, decide_eq_true_eq, decide_eq_false_iff_not]
      intro hij hjk hik
      exact noTriangle G ht hij.symm hjk hik)
    lowCore
  let e : Fin t ≃ ↥W := p.trans e₀
  have adjacency (i j : Fin t) :
      decide (G.Adj (e i) (e j)) = Erdos23Enumeration.adj word i.val j.val := by
    exact congrFun (congrFun hmatrix i) j
  obtain ⟨rows, lower, hc⟩ := verified word hmem
  let profiles (x : V) :=
    Erdos23Enumeration.encodeMask t (fun i =>
      if h : i < t then decide (G.Adj x (e ⟨i, h⟩)) else false)
  have bits (x : V) (i : Fin t) :
      (profiles x).testBit i.val = decide (G.Adj x (e i)) := by
    change (Erdos23Enumeration.encodeMask t _).testBit i.val = _
    rw [Erdos23Enumeration.testBit_encodeMask, decide_eq_true i.isLt, Bool.true_and, dif_pos i.isLt]
  have tInsert : insert v W = T := insert_erase vT
  have vnotW : v ∉ W := Finset.notMem_erase _ _
  have intoW (x : V) : Erdos23Profile.ones t (profiles x) = degreeOn G W x := by
    rw [Erdos23Profile.ones_eq_sum, degreeOn, ← weight_sum_equiv W e]
    apply sum_congr rfl
    intro i _
    simp [bits, w]
  have intoT (x : V) : degreeOn G T x = w G x v + Erdos23Profile.ones t (profiles x) := by
    rw [← tInsert, degreeOn, sum_insert vnotW, intoW]
    rfl
  have maskMass : 2 * Erdos23Profile.maskEdges t word = mass G W := by
    have h := Erdos23Enumeration.even_orderedEdges A asym aloop
    have same := Erdos23Enumeration.orderedEdges_relabel A p
    rw [hmatrix] at same
    rw [Erdos23Profile.maskEdges, same, Nat.mul_comm 2, Nat.div_mul_cancel h, ha]
  apply (Erdos23Profile.checked_profiles_impossible rows lower hc cardS heLo heHi
    (profile := profiles) ?_ ?_ ?_ ?_).elim
  · have h := mass_union_independent G disjoint independent
    rw [union, mass_eq, massT] at h
    have hd : (∑ x ∈ S, degreeOn G T x) = d + ∑ x ∈ S, Erdos23Profile.ones t (profiles x) := by
      simp_rw [intoT, sum_add_distrib]
      congr 1
      rw [← cardS]
      calc
        _ = ∑ _ ∈ S, (1 : ℕ) := by
          apply sum_congr rfl
          intro x hx
          have hvx : G.Adj v x := by simpa [S] using hx
          simp [w, hvx.symm]
        _ = S.card := by simp
    omega
  · intro i
    have coreDegree : Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) i =
        degreeOn G W (e i) := by
      rw [degreeOn, ← weight_sum_equiv W e]
      unfold Erdos23Enumeration.degree
      apply sum_congr rfl
      intro j _
      simp [Erdos23Enumeration.matrix, ← adjacency, w]
    have intoS : (∑ x ∈ S, if (profiles x).testBit i.val then 1 else 0) = degreeOn G S (e i) := by
      apply sum_congr rfl
      intro x _
      simp [bits, w, G.adj_comm]
    have hvz : w G (e i) v = 0 := by
      have hw : (e i : V) ∈ T := mem_of_mem_erase (e i).property
      simp [w, G.adj_comm, isolated _ hw]
    have dt : degreeOn G T (e i) = degreeOn G W (e i) := by
      rw [← tInsert, degreeOn, sum_insert vnotW, hvz, zero_add]
      rfl
    have hdeg : degreeOn G S (e i) + degreeOn G T (e i) = G.degree (e i) := by
      rw [← degreeOn_eq G (e i), ← union]
      unfold degreeOn
      rw [sum_union disjoint]
    rw [coreDegree, intoS, ← dt, add_comm, hdeg]
    exact hmax _
  · intro colors
    let c (x : V) : Fin 2 :=
      if hx : x ∈ W then if colors.testBit (e.symm ⟨x, hx⟩).val then 1 else 0 else 0
    have cv : c v = 0 := dif_neg vnotW
    have ci (i : Fin t) : c (e i) = if colors.testBit i.val then 1 else 0 := by
      simp [c, (e i).property]
    have cross (x : V) (hx : x ∈ S) :
        min (colorDegree G T c x 0) (colorDegree G T c x 1) =
          Erdos23Profile.addedLoss t colors (profiles x) := by
      rw [Erdos23Profile.addedLoss_eq_sum]
      have one : w G x v = 1 := by
        have h : G.Adj v x := by simpa [S] using hx
        simp [w, h.symm]
      simp only [colorDegree, ← tInsert, sum_insert vnotW, cv, one,
        Fin.zero_ne_one, if_false, zero_add]
      simp_rw [← weight_sum_equiv W e, ci]
      congr 1
      · congr 1
        apply sum_congr rfl
        intro i _
        simp only [bits, w]
        cases colors.testBit i.val <;> by_cases h : G.Adj x (e i) <;> simp [h]
      · apply sum_congr rfl
        intro i _
        simp only [bits, w]
        cases colors.testBit i.val <;> by_cases h : G.Adj x (e i) <;> simp [h]
    let D : Erdos23Enumeration.AdjMatrix t :=
      fun i j => Erdos23Enumeration.adj word i.val j.val &&
        (colors.testBit i.val == colors.testBit j.val)
    have symmetric : Erdos23Enumeration.Symmetric D := by
      intro i j
      simp only [D, Erdos23Enumeration.adj_symm word i.val j.val]
      cases colors.testBit i.val <;> cases colors.testBit j.val <;> rfl
    have loopless : Erdos23Enumeration.Loopless D := by
      intro i
      simp [D, Erdos23Enumeration.adj]
    have coreLoss : Erdos23Enumeration.orderedEdges D = loss G c W := by
      unfold Erdos23Enumeration.orderedEdges Erdos23Enumeration.degree loss total
      simp_rw [← weight_sum_equiv W e]
      apply sum_congr rfl
      intro i _
      apply sum_congr rfl
      intro j _
      by_cases hg : G.Adj (e i) (e j)
      · cases hi : colors.testBit i.val <;> cases hj : colors.testBit j.val <;>
          simp [D, mono, w, ci, ← adjacency, hg, hi, hj]
      · simp [D, mono, w, ← adjacency, hg]
    have hl : 2 * Erdos23Profile.maskLoss t word colors = loss G c W := by
      change 2 * (Erdos23Enumeration.orderedEdges D / 2) = _
      rw [Nat.mul_comm 2, Nat.div_mul_cancel (Erdos23Enumeration.even_orderedEdges D symmetric loopless),
        coreLoss]
    obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S T disjoint independent c
    rw [union, lossT c, ← hl] at hf
    have hcross := sum_congr (s₁ := S) rfl cross
    rw [hcross] at hf
    have hb := bad f
    omega
  · intro x hx
    refine ⟨Erdos23Enumeration.encodeMask_lt _ _, ?_⟩
    intro i j hi hj
    rw [bits, decide_eq_true_eq] at hi hj
    rw [← adjacency, decide_eq_false_iff_not]
    exact noTriangle G ht hi hj

/-- At degree at least 14, a neighborhood cut leaves at most ten nonisolated vertices
on its other side. Mantel's theorem bounds their edges by 25. -/
theorem cut_of_degree_ge_fourteen (G : SimpleGraph V) (ht : G.CliqueFree 3) (v : V)
    (hv : 14 ≤ G.degree v) : ∃ c, loss G c univ ≤ 50 := by
  classical
  let S := G.neighborFinset v
  let T : Finset V := univ \ S
  let W := T.erase v
  have vT : v ∈ T := by simp [T, S]
  have disjoint : Disjoint S T := Finset.disjoint_left.2 (fun _ hs ht => (mem_sdiff.1 ht).2 hs)
  have union : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have hs : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y :=
    fun x hx y hy => noTriangle G ht ((G.mem_neighborFinset v x).1 hx) ((G.mem_neighborFinset v y).1 hy)
  have hz : (∑ x ∈ W, w G v x) = 0 := by
    apply sum_eq_zero
    intro x hx
    have ht : x ∈ T := mem_of_mem_erase hx
    have hn : ¬ G.Adj v x := fun ha => (mem_sdiff.1 ht).2 ((G.mem_neighborFinset v x).2 ha)
    simp [w, hn]
  have eqMass : mass G T = mass G W := by
    unfold mass
    rw [decompose (w G) (by intro i j; simp [w, G.adj_comm i j]) (by intro i; simp [w]) T vT]
    change total (w G) W + 2 * (∑ x ∈ W, w G v x) = _
    rw [hz]
    simp
  have cardW : W.card ≤ 10 := by
    change 14 ≤ S.card at hv
    rw [show W = T.erase v by rfl, card_erase_of_mem vT]
    change (univ \ S).card - 1 ≤ 10
    rw [card_sdiff_of_subset (subset_univ S)]
    simp only [card_univ, Fintype.card_fin, V]
    omega
  let J := G.induce (W : Set V)
  have hJ : J.CliqueFree 3 := by
    apply (G.cliqueFree_induce_iff (W : Set V) 3).2
    intro A _ hA
    exact ht A hA
  have hE := SimpleGraph.CliqueFree.card_edgeFinset_le (r := 2) hJ
  dsimp only at hE
  have hsize : Fintype.card ↥(↑W : Set V) = W.card := Fintype.card_coe W
  rw [hsize] at hE
  have hrem : (W.card % 2).choose 2 = 0 := Nat.choose_eq_zero_of_lt (Nat.mod_lt _ (by decide))
  have hsq : W.card ^ 2 ≤ 100 := by
    simpa [pow_two] using Nat.mul_le_mul cardW cardW
  have hj : J.edgeFinset.card ≤ 25 := by
    dsimp at hE
    rw [hrem] at hE
    omega
  have massW : mass G W = 2 * J.edgeFinset.card := by
    rw [J.two_mul_card_edgeFinset, Finset.card_filter, Fintype.sum_prod_type]
    change (∑ x ∈ W, ∑ y ∈ W, w G x y) = ∑ x : W, ∑ y : W, w G x y
    have h (x : V) := sum_coe_sort W (w G x)
    simp_rw [h]
    exact (sum_coe_sort W (fun x : V => ∑ y ∈ W, w G x y)).symm
  obtain ⟨c, _, hc⟩ := exists_loss_extend_independent G S T disjoint hs (fun _ => 0)
  rw [union] at hc
  have hcut : loss G (fun _ => 0) T = mass G T := by
    have h : mono G (fun _ => 0) = w G := by
      funext x y
      simp [mono]
    simp only [loss, mass, h]
  rw [hcut, eqMass, massW] at hc
  simp [colorDegree] at hc
  exact ⟨c, by omega⟩

end N5Reduction
