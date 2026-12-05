import BipartiteResidual
import ProfileCertificate
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum

/-!
Transfer exact residual cut certificates at any order and loss budget.
The proof is the finite-type version of the order-25 rooted cut reduction.
-/

namespace Erdos23Catalogue.RootedProfile

open Finset SimpleGraph
open scoped Classical

variable {V : Type*}

private noncomputable def w (G : SimpleGraph V) (i j : V) : ℕ := if G.Adj i j then 1 else 0
private def total (a : V → V → ℕ) (U : Finset V) := ∑ i ∈ U, ∑ j ∈ U, a i j
private noncomputable def mass (G : SimpleGraph V) := total (w G)
private noncomputable def mono (G : SimpleGraph V) (c : V → Fin 2) (i j : V) : ℕ :=
  if c i = c j then w G i j else 0
noncomputable def loss (G : SimpleGraph V) (c : V → Fin 2) := total (mono G c)

private theorem decompose (a : V → V → ℕ) (sym : ∀ i j, a i j = a j i)
    (diag : ∀ i, a i i = 0) (U : Finset V) {x : V} (hx : x ∈ U) :
    total a U = total a (U.erase x) + 2 * (∑ j ∈ U.erase x, a x j) := by
  have h := Finset.insert_erase hx
  let B := U.erase x
  have hn : x ∉ B := Finset.notMem_erase x U
  change total a U = total a B + 2 * ∑ j ∈ B, a x j
  calc total a U = total a (insert x B) := congrArg (total a) h.symm
       _ = _ := by
         simp only [total, sum_insert hn, diag, zero_add, sum_add_distrib]
         conv_lhs => enter [2, 1, 2, i]; rw [sym i x]
         rw [two_mul]; ac_rfl

private noncomputable def degreeOn (G : SimpleGraph V) (U : Finset V) (x : V) := ∑ j ∈ U, w G x j

private noncomputable def colorDegree (G : SimpleGraph V) (T : Finset V) (c : V → Fin 2)
    (x : V) (b : Fin 2) : ℕ :=
  ∑ y ∈ T, if c y = b then w G x y else 0

private theorem exists_loss_extend_independent (G : SimpleGraph V) (S T : Finset V)
    (disjoint : Disjoint S T) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (c : V → Fin 2) :
    ∃ f : V → Fin 2, (∀ y ∈ T, f y = c y) ∧
      loss G f (S ∪ T) =
        loss G c T + 2 * ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
  let chooseColor (x : V) : Fin 2 :=
    if colorDegree G T c x 0 ≤ colorDegree G T c x 1 then 0 else 1
  let f (x : V) : Fin 2 := if x ∈ S then chooseColor x else c x
  have agree (x : V) (hx : x ∈ T) : f x = c x := by
    have hnot : x ∉ S := fun hs => Finset.disjoint_left.1 disjoint hs hx
    simp [f, hnot]
  refine ⟨f, agree, ?_⟩
  have insideS : (∑ x ∈ S, ∑ y ∈ S, mono G f x y) = 0 := by
    apply sum_eq_zero
    intro x hx
    apply sum_eq_zero
    intro y hy
    simp [mono, w, independent x hx y hy]
  have insideT : (∑ x ∈ T, ∑ y ∈ T, mono G f x y) = loss G c T := by
    unfold loss total
    apply sum_congr rfl
    intro x hx
    apply sum_congr rfl
    intro y hy
    rw [mono, mono, agree x hx, agree y hy]
  have cross : (∑ x ∈ S, ∑ y ∈ T, mono G f x y) =
      ∑ x ∈ S, min (colorDegree G T c x 0) (colorDegree G T c x 1) := by
    apply sum_congr rfl
    intro x hx
    have hcost : (∑ y ∈ T, mono G f x y) = colorDegree G T c x (chooseColor x) := by
      unfold colorDegree
      apply sum_congr rfl
      intro y hy
      rw [mono, agree y hy]
      have fx : f x = chooseColor x := if_pos hx
      simp only [fx, eq_comm (a := chooseColor x)]
    rw [hcost]
    by_cases h : colorDegree G T c x 0 ≤ colorDegree G T c x 1
    · simp [chooseColor, h]
    · simp [chooseColor, h, min_eq_right (le_of_not_ge h)]
  have crossSym : (∑ x ∈ T, ∑ y ∈ S, mono G f x y) =
      ∑ x ∈ S, ∑ y ∈ T, mono G f x y := by
    rw [sum_comm]
    apply sum_congr rfl
    intro x _
    apply sum_congr rfl
    intro y _
    simp [mono, eq_comm (a := f x), w, G.adj_comm]
  simp only [loss, total]
  simp only [sum_union disjoint, sum_add_distrib, insideS, crossSym, insideT, zero_add]
  change _ = loss G c T + _
  rw [cross]
  omega

private theorem mass_eq [Fintype V] (G : SimpleGraph V) :
    mass G univ = 2 * G.edgeFinset.card := by
  rw [G.two_mul_card_edgeFinset, Finset.card_filter, mass, total, ← Finset.sum_product']
  rfl

private theorem degreeOn_eq [Fintype V] (G : SimpleGraph V) (x : V) :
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

variable [Fintype V]

/-- Each vertex outside the mask has a neighbor inside it. -/
def dominatingMask (t word mask : ℕ) : Prop :=
  ∀ i : Fin t, mask.testBit i.val = false →
    ∃ j : Fin t, mask.testBit j.val = true ∧ Erdos23Enumeration.adj word i.val j.val = true

instance (t word mask : ℕ) : Decidable (dominatingMask t word mask) := by
  unfold dominatingMask
  infer_instance

open Erdos23Profile in
private def verifiesWithSaturation {t : ℕ} (saturated : Bool)
    (lo hi d beta word : ℕ) (rows : List (Row t × ℕ)) (lower : ℤ) : Prop :=
  (∀ mask : Fin (2 ^ t), independentMask t word mask.val →
    (saturated = true → 2 ≤ ones t mask.val ∧ ones t mask.val < d ∧
      dominatingMask t word mask.val) →
    lower ≤ combined rows (fun row => coefficient row mask.val)) ∧
  combined rows
      (bound lo hi d beta (maskEdges t word)
        (Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word)) (maskLoss t word)) <
    (d : ℤ) * lower

/-- In a maximal triangle-free graph, the neighbors of a root have
independent, dominating profiles in its strictly nonneighboring vertices. -/
def verifiesSaturated {t : ℕ} (lo hi d beta word : ℕ)
    (rows : List (Erdos23Profile.Row t × ℕ)) (lower : ℤ) : Prop :=
  verifiesWithSaturation true lo hi d beta word rows lower

instance {t : ℕ} (lo hi d beta word : ℕ) (rows : List (Erdos23Profile.Row t × ℕ))
    (lower : ℤ) : Decidable (verifiesSaturated lo hi d beta word rows lower) := by
  unfold verifiesSaturated verifiesWithSaturation
  infer_instance

open Erdos23Profile in
theorem verifiesSaturated_of_parts {t lo hi d beta word : ℕ} {rows : List (Row t × ℕ)}
    {lower : ℤ}
    (hprofiles : ∀ mask : Fin (2 ^ t), independentMask t word mask.val →
      2 ≤ ones t mask.val → ones t mask.val < d → dominatingMask t word mask.val →
      lower ≤ combined rows (fun row => coefficient row mask.val))
    (hbound : combined rows
      (bound lo hi d beta (maskEdges t word)
        (Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word)) (maskLoss t word)) <
      (d : ℤ) * lower) :
    verifiesSaturated lo hi d beta word rows lower :=
  ⟨fun mask hind h => hprofiles mask hind (h rfl).1 (h rfl).2.1 (h rfl).2.2, hbound⟩

set_option maxHeartbeats 1500000 in
private theorem cut_of_verified_residual_core {t d lo hi budget : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = Fintype.card V)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (saturated : Bool)
    (hcommon : saturated = true →
      ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hmin : saturated = true → ∀ x, 3 ≤ G.degree x)
    (excludeBipartite : Bool)
    (hhex : excludeBipartite = true → saturated = true ∧ ¬AndrasfaiStructure.NoHexagon G)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t (budget + 1) masks)
    (verified : ∀ word ∈ masks,
      (∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
        verifiesWithSaturation saturated lo hi d (budget + 1) word rows lower) ∨
      (excludeBipartite = true ∧ completeBipartiteWord t word)) :
    ∃ c, loss G c univ ≤ 2 * budget := by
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
    rw [card_univ]
    omega
  have independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y := by
    intro x hx y hy hxy
    have hvx : G.Adj v x := by simpa [S] using hx
    have hvy : G.Adj v y := by simpa [S] using hy
    exact noTriangle G ht hvx hvy hxy
  have isolated : ∀ x ∈ T, ¬ G.Adj v x := by
    intro x hx h
    exact (Finset.mem_sdiff.1 hx).2 (by simpa [S] using h)
  have lossT (c : V → Fin 2) : loss G c T = loss G c W := by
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
  have lowCore : 2 * (budget + 1) ≤ Erdos23Enumeration.orderedEdges A := by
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
  rcases verified word hmem with ⟨rows, lower, hc⟩ | ⟨hex, hbip⟩
  swap
  · obtain ⟨hs, hno⟩ := hhex hex
    let E : Fin t ↪ V := ⟨fun i => e i, fun _ _ h => e.injective (Subtype.ext h)⟩
    apply hno
    apply noHexagon_of_bipartite_word G ht (hcommon hs) v E _ _ _ hbip
    · intro x hx hxv
      have hxW : x ∈ W :=
        mem_erase.2 ⟨hx, mem_sdiff.2 ⟨mem_univ _, by simpa [S] using hxv⟩⟩
      exact ⟨e.symm ⟨x, hxW⟩, congrArg Subtype.val (e.apply_symm_apply _)⟩
    · intro i
      exact ⟨(mem_erase.1 (e i).property).1,
        isolated _ (mem_of_mem_erase (e i).property)⟩
    · intro i j
      rw [← adjacency i j, decide_eq_true_eq]
      rfl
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
  apply (Erdos23Profile.profiles_impossible rows lower cardS heLo heHi
    (profile := profiles) ?_ ?_ ?_ ?_ hc.2).elim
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
    refine hc.1 ⟨profiles x, Erdos23Enumeration.encodeMask_lt _ _⟩ ?_ ?_
    · intro i j hi hj
      rw [bits, decide_eq_true_eq] at hi hj
      rw [← adjacency, decide_eq_false_iff_not]
      exact noTriangle G ht hi hj
    · intro hs
      have hvx : G.Adj v x := by simpa [S] using hx
      have htotal : degreeOn G T x = G.degree x := by
        rw [← degreeOn_eq G x, ← union]
        unfold degreeOn
        rw [sum_union disjoint]
        have hzero : (∑ y ∈ S, w G x y) = 0 := by
          apply sum_eq_zero
          intro y hy
          simp [w, independent x hx y hy]
        rw [hzero, zero_add]
      have hvxw : w G x v = 1 := by simp [w, hvx.symm]
      have hdeg : G.degree x = 1 + Erdos23Profile.ones t (profiles x) := by
        rw [← htotal, intoT, hvxw]
      change 2 ≤ Erdos23Profile.ones t (profiles x) ∧ Erdos23Profile.ones t (profiles x) < d ∧
        dominatingMask t word (profiles x)
      refine ⟨by have := hmin hs x; omega, by have := hmax x; omega, ?_⟩
      intro i hi
      have hni : ¬G.Adj x (e i) := by simpa [bits] using hi
      have hiT : (e i : V) ∈ T := mem_of_mem_erase (e i).property
      have hix : x ≠ (e i : V) := fun h => (Finset.disjoint_left.1 disjoint hx) (h ▸ hiT)
      obtain ⟨z, hxz, hiz⟩ := hcommon hs x (e i) hix hni
      have hzT : z ∈ T := by
        refine Finset.mem_sdiff.2 ⟨mem_univ _, ?_⟩
        exact fun hzS => independent x hx z hzS hxz
      have hzv : z ≠ v := fun h => isolated _ hiT (h ▸ hiz).symm
      let j := e.symm ⟨z, mem_erase.2 ⟨hzv, hzT⟩⟩
      have hj : (e j : V) = z := congrArg Subtype.val (e.apply_symm_apply _)
      exact ⟨j, by simp [bits, hj, hxz], by simp [← adjacency, hj, hiz]⟩

theorem cut_of_verified_residual {t d lo hi budget : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = Fintype.card V)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t (budget + 1) masks)
    (verified : ∀ word ∈ masks, ∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
      Erdos23Profile.verifies lo hi d (budget + 1) word rows lower) :
    ∃ c, loss G c univ ≤ 2 * budget := by
  apply cut_of_verified_residual_core G ht v horder hv hmax heLo heHi false
    (by simp) (by simp) false (by simp) masks coverage
  intro word hw
  obtain ⟨rows, lower, hc⟩ := verified word hw
  exact Or.inl ⟨rows, lower, fun mask hind _ => hc.1 mask hind, hc.2⟩


private theorem bool_cut_of_fin_cut (G : SimpleGraph V) (c : V → Fin 2) (b : ℕ)
    (hc : loss G c univ ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ b := by
  have heq (a b : Fin 2) : decide (a = 1) = decide (b = 1) ↔ a = b := by
    fin_cases a <;> fin_cases b <;> decide
  refine ⟨fun x => decide (c x = 1), ?_⟩
  have hsum : (∑ x, ∑ y, if G.Adj x y ∧ decide (c x = 1) = decide (c y = 1) then (1 : ℕ) else 0)
      = loss G c univ := by
    unfold loss total
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    by_cases hxy : G.Adj x y <;> by_cases h : c x = c y <;> simp [mono, w, heq, hxy, h]
  rwa [hsum]

/-- A checked residual certificate bounds the ordered monochromatic count. -/
theorem bool_cut_of_verified_residual {t d lo hi budget : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = Fintype.card V)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t (budget + 1) masks)
    (verified : ∀ word ∈ masks, ∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
      Erdos23Profile.verifies lo hi d (budget + 1) word rows lower) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
      2 * budget := by
  obtain ⟨c, hc⟩ := cut_of_verified_residual G ht v horder hv hmax heLo heHi masks coverage verified
  exact bool_cut_of_fin_cut G c _ hc

/-- A residual certificate for a maximal triangle-free graph of minimum degree at least three. -/
theorem bool_cut_of_saturated_residual {t d lo hi budget : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = Fintype.card V)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (hcommon : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (hmin : ∀ x, 3 ≤ G.degree x)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t (budget + 1) masks)
    (verified : ∀ word ∈ masks, ∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
      verifiesSaturated lo hi d (budget + 1) word rows lower) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
      2 * budget := by
  obtain ⟨c, hc⟩ := cut_of_verified_residual_core G ht v horder hv hmax heLo heHi true
    (fun _ => hcommon) (fun _ => hmin) false (by simp) masks coverage
    (fun word hw => Or.inl (verified word hw))
  exact bool_cut_of_fin_cut G c _ hc

/-- An induced six-cycle excludes complete bipartite residuals with isolates. -/
theorem bool_cut_of_hexagon_residual {t d lo hi budget : ℕ} (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (v : V) (horder : t + d + 1 = Fintype.card V)
    (hv : G.degree v = d) (hmax : ∀ x, G.degree x ≤ d)
    (heLo : lo ≤ G.edgeFinset.card) (heHi : G.edgeFinset.card ≤ hi)
    (hcommon : AndrasfaiStructure.Saturated G) (hmin : ∀ x, 3 ≤ G.degree x)
    (hhex : ¬AndrasfaiStructure.NoHexagon G)
    (masks : List ℕ) (coverage : Erdos23Enumeration.Covers t (budget + 1) masks)
    (verified : ∀ word ∈ masks,
      (∃ rows : List (Erdos23Profile.Row t × ℕ), ∃ lower,
        verifiesSaturated lo hi d (budget + 1) word rows lower) ∨ completeBipartiteWord t word) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤
      2 * budget := by
  obtain ⟨c, hc⟩ := cut_of_verified_residual_core G ht v horder hv hmax heLo heHi true
    (fun _ => hcommon) (fun _ => hmin) true (fun _ => ⟨rfl, hhex⟩) masks coverage
    (fun word hw => (verified word hw).imp id (fun hbip => ⟨rfl, hbip⟩))
  exact bool_cut_of_fin_cut G c _ hc

private def fourColorCut (r : Fin 3) (i : Fin 4) : Fin 2 :=
  if i = 0 ∨ i.val = r.val + 1 then 1 else 0

private theorem fourColorCut_pair :
    ∀ i j : Fin 4, i ≠ j →
      (∑ r : Fin 3, if fourColorCut r i = fourColorCut r j then (1 : ℕ) else 0) = 1 := by
  decide +kernel

private theorem fourColorCut_side :
    ∀ r : Fin 3, (∑ i : Fin 4, if fourColorCut r i = 1 then (1 : ℕ) else 0) = 2 := by
  decide +kernel

private theorem even_loss_univ (G : SimpleGraph (Fin 23)) (c : Fin 23 → Fin 2) :
    2 ∣ loss G c univ := by
  let H : SimpleGraph (Fin 23) := {
    Adj := fun i j => G.Adj i j ∧ c i = c j
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
    loopless := ⟨fun _ h => h.1.ne rfl⟩ }
  have hs : loss G c univ = mass H univ := by
    unfold loss mass total
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    by_cases he : G.Adj i j <;> by_cases hc : c i = c j <;> simp [mono, w, H, he, hc]
  rw [hs, mass_eq]
  exact dvd_mul_right _ _

set_option maxHeartbeats 1500000 in
/-- At maximum degree six, the strict nonneighbors of a degree-four vertex
have four designated neighbor classes. Only two incidences can lie outside
these designated classes. -/
theorem cut23_of_degree_four_max_six (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hcommon : ∀ x y, x ≠ y → ¬G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z)
    (v : Fin 23) (hv : G.degree v = 4) (hd : ∀ x, G.degree x ≤ 6) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  classical
  let _ : DecidableEq (Fin 23) := Classical.decEq _
  let S := G.neighborFinset v
  let T : Finset (Fin 23) := univ \ S
  let R := T.erase v
  have hs : S.card = 4 := hv
  have hvT : v ∈ T := by simp [T, S]
  have hvR : v ∉ R := notMem_erase _ _
  have hT : insert v R = T := insert_erase hvT
  have hR : R.card = 18 := by
    unfold R T
    rw [card_erase_of_mem hvT, card_sdiff_of_subset (subset_univ S), card_univ, Fintype.card_fin, hs]
  have hdis : Disjoint S T := disjoint_left.mpr fun _ hS hT => (mem_sdiff.mp hT).2 hS
  have hunion : S ∪ T = univ := by
    ext x
    by_cases h : x ∈ S <;> simp [T, h]
  have hind : ∀ x ∈ S, ∀ y ∈ S, ¬G.Adj x y :=
    fun x hx y hy => noTriangle G ht ((G.mem_neighborFinset v x).mp hx)
      ((G.mem_neighborFinset v y).mp hy)
  have hnear (x : ↥R) : ∃ a : ↥S, G.Adj (a : Fin 23) (x : Fin 23) := by
    have hx : (x : Fin 23) ∈ T := mem_of_mem_erase x.property
    have hn : ¬G.Adj v x := fun h => (mem_sdiff.mp hx).2 ((G.mem_neighborFinset v x).mpr h)
    obtain ⟨a, hva, hxa⟩ := hcommon v x (mem_erase.mp x.property).1.symm hn
    exact ⟨⟨a, (G.mem_neighborFinset v a).mpr hva⟩, hxa.symm⟩
  choose near hnear' using hnear
  let label : ↥S ≃ Fin 4 := equivFinOfCardEq hs
  let col (r : Fin 3) (x : Fin 23) : Fin 2 :=
    if hx : x ∈ R then fourColorCut r (label (near ⟨x, hx⟩)) else 0
  have hRv (x : Fin 23) (hx : x ∈ R) : ¬G.Adj v x :=
    fun h => (mem_sdiff.mp (mem_of_mem_erase hx)).2 ((G.mem_neighborFinset v x).mpr h)
  have hstar (x : ↥S) : w G x v = 1 := by
    have h := (G.mem_neighborFinset v x).mp x.property
    simp [w, h.symm]
  have hloss (c : Fin 23 → Fin 2) : loss G c T = loss G c R := by
    unfold loss
    rw [decompose _ (fun i j => by simp [mono, w, G.adj_comm i j, eq_comm (a := c i)])
      (fun i => by simp [mono, w]) T hvT]
    have hz : (∑ j ∈ R, mono G c v j) = 0 := by
      apply sum_eq_zero
      intro j hj
      simp [mono, w, hRv j hj]
    rw [show T.erase v = R by rfl]
    simp [hz]
  have m0 : mono G (fun _ => 0) = w G := by
    funext i j
    simp [mono]
  have hmass : mass G T = mass G R := by
    simpa only [loss, mass, m0] using hloss (fun _ => 0)
  have htwo (x : ↥S) : degreeOn G T x = 1 + degreeOn G R x := by
    rw [← hT, degreeOn, sum_insert hvR, hstar]
    rfl
  let incidence := ∑ x : ↥S, degreeOn G R x
  have hcost (x : ↥S) : degreeOn G R x ≤ 5 := by
    have hk : degreeOn G T x ≤ G.degree x := by
      rw [← degreeOn_eq]
      exact sum_le_sum_of_subset (subset_univ T)
    rw [htwo] at hk
    have hb := hd x
    omega
  have hincHi : incidence ≤ 20 := by
    have hh := sum_le_sum (s := (univ : Finset ↥S)) fun x _ => hcost x
    simpa [incidence, sum_const, Fintype.card_coe, hs] using hh
  have hincSwap : incidence = ∑ y : ↥R, ∑ x : ↥S, w G x y := by
    calc
      incidence = ∑ x : ↥S, ∑ y : ↥R, w G x y := by
        unfold incidence degreeOn
        refine sum_congr rfl fun x _ => ?_
        exact (sum_coe_sort R (w G x)).symm
      _ = _ := sum_comm
  have hincLo : 18 ≤ incidence := by
    rw [hincSwap]
    have hl (y : ↥R) : 1 ≤ ∑ x : ↥S, w G x y := by
      have hm := single_le_sum (s := (univ : Finset ↥S)) (f := fun x : ↥S => w G x y)
        (fun _ _ => Nat.zero_le _) (mem_univ (near y))
      simpa [w, hnear' y] using hm
    have hh := sum_le_sum (s := (univ : Finset ↥R)) fun y _ => hl y
    simpa [Fintype.card_coe, hR] using hh
  have hm : 2 * G.edgeFinset.card = mass G R + 2 * (4 + incidence) := by
    have h := mass_union_independent G hdis hind
    rw [hunion, mass_eq, hmass, ← sum_coe_sort] at h
    simp_rw [htwo, sum_add_distrib, sum_const, card_univ, Fintype.card_coe, hs] at h
    simpa [incidence] using h
  have hEdges : G.edgeFinset.card ≤ 69 := by
    have h := sum_le_sum (s := (univ : Finset (Fin 23))) fun x _ => hd x
    simp only [G.sum_degrees_eq_twice_card_edges, sum_const, card_univ,
      Fintype.card_fin, Nat.nsmul_eq_mul] at h
    omega
  have haverage : (∑ r, loss G (col r) R) = mass G R := by
    unfold loss total mass
    rw [sum_comm]
    conv_lhs => enter [2, x]; rw [sum_comm]
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    by_cases hxy : G.Adj x y
    · have hne : label (near ⟨x, hx⟩) ≠ label (near ⟨y, hy⟩) := by
        intro h
        have he := label.injective h
        have ha := hnear' ⟨x, hx⟩
        have hb := he.symm ▸ hnear' ⟨y, hy⟩
        exact noTriangle G ht ha hb hxy
      simpa [mono, w, col, hx, hy, hxy] using fourColorCut_pair _ _ hne
    · simp [mono, w, hxy]
  obtain ⟨r, hr⟩ : ∃ r, loss G (col r) R ≤ 31 := by
    by_contra! hn
    have h := sum_le_sum (s := (univ : Finset (Fin 3))) (f := fun _ => 32)
      (g := fun r => loss G (col r) R) fun r _ => Nat.succ_le_of_lt (hn r)
    simp only [haverage, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul] at h
    omega
  let assigned (x : ↥S) : Fin 2 := if fourColorCut r (label x) = 1 then 0 else 1
  have hmin (x : ↥S) :
      min (colorDegree G T (col r) x 0) (colorDegree G T (col r) x 1) ≤
        colorDegree G T (col r) x (assigned x) := by
    by_cases h : fourColorCut r (label x) = 1 <;> simp [assigned, h]
  let pay (x : ↥S) (y : ↥R) : ℕ :=
    if col r y = assigned x then w G x y else 0
  have hpay (x : ↥S) (y : ↥R) :
      pay x y + (if near y = x then 1 else 0) ≤ w G x y := by
    by_cases he : near y = x
    · have hxy : G.Adj (x : Fin 23) (y : Fin 23) := he ▸ hnear' y
      have hneq : col r y ≠ assigned x := by
        simp only [col, y.property, dif_pos, he, assigned]
        have h (b : Fin 2) : b ≠ (if b = 1 then 0 else 1) := by fin_cases b <;> decide
        exact h _
      simp [pay, he, hneq, w, hxy]
    · by_cases h : col r y = assigned x <;> simp [he, pay, h]
  have hpaySum : (∑ x : ↥S, ∑ y : ↥R, pay x y) ≤ 2 := by
    have h := sum_le_sum (s := (univ : Finset ↥S)) fun x _ =>
      sum_le_sum (s := (univ : Finset ↥R)) fun y _ => hpay x y
    simp only [sum_add_distrib] at h
    rw [sum_comm (f := fun x y => if near y = x then (1 : ℕ) else 0)] at h
    have hsimp : (∑ y : ↥R, ∑ x : ↥S, if near y = x then (1 : ℕ) else 0) = 18 := by
      simp [sum_ite_eq, hR]
    have hswap : (∑ x : ↥S, ∑ y : ↥R, w G x y) = incidence :=
      sum_comm.trans hincSwap.symm
    rw [hsimp, hswap] at h
    omega
  have hcenter : (∑ x : ↥S, if col r v = assigned x then (1 : ℕ) else 0) = 2 := by
    have hEq (x : ↥S) : (if col r v = assigned x then (1 : ℕ) else 0) =
        if fourColorCut r (label x) = 1 then 1 else 0 := by
      simp only [col, hvR, assigned]
      by_cases hi : fourColorCut r (label x) = 1 <;> simp [hi]
    simp_rw [hEq]
    exact (Equiv.sum_comp label (fun i => if fourColorCut r i = 1 then (1 : ℕ) else 0)).trans
      (fourColorCut_side r)
  have hcross :
      (∑ x ∈ S, min (colorDegree G T (col r) x 0) (colorDegree G T (col r) x 1)) ≤ 4 := by
    rw [← sum_coe_sort]
    calc
      _ ≤ ∑ x : ↥S, colorDegree G T (col r) x (assigned x) :=
        sum_le_sum fun x _ => hmin x
      _ = (∑ x : ↥S, if col r v = assigned x then (1 : ℕ) else 0) +
          ∑ x : ↥S, ∑ y : ↥R, pay x y := by
        have hrow (x : ↥S) : colorDegree G T (col r) x (assigned x) =
            (if col r v = assigned x then (1 : ℕ) else 0) + ∑ y : ↥R, pay x y := by
          unfold colorDegree
          rw [← hT, sum_insert hvR, hstar, ← sum_coe_sort]
        simp_rw [hrow, sum_add_distrib]
      _ ≤ _ := by rw [hcenter]; omega
  obtain ⟨f, _, hf⟩ := exists_loss_extend_independent G S T hdis hind (col r)
  rw [hunion, hloss] at hf
  obtain ⟨k, hk⟩ := even_loss_univ G f
  exact bool_cut_of_fin_cut G f 38 (by omega)

end Erdos23Catalogue.RootedProfile
