import AndrasfaiStructure
import AndrasfaiWeights
import ArcEleven
import GrotzschObstruction

/-!
High-minimum-degree cases of the 23- and 25-vertex bipartization bounds.
-/

open Finset SimpleGraph
open scoped BigOperators Classical

namespace Erdos23Catalogue

private def firstOfOpposite (i : Fin 3) : Fin 6 := i.castLE (by decide)

private def secondOfOpposite (i : Fin 3) : Fin 6 := firstOfOpposite i + 3

private def hexagonAdj (i j : Fin 6) : Prop := i + 1 = j ∨ j + 1 = i

private instance (i j : Fin 6) : Decidable (hexagonAdj i j) := by
  unfold hexagonAdj
  infer_instance

private theorem hexagon_opposites_distinct : ∀ i,
    firstOfOpposite i ≠ secondOfOpposite i ∧
      ¬hexagonAdj (firstOfOpposite i) (secondOfOpposite i) := by
  decide +kernel

private theorem hexagon_opposites_cover : ∀ i j,
    j ≠ firstOfOpposite i → j ≠ secondOfOpposite i →
      hexagonAdj (firstOfOpposite i) j ∨ hexagonAdj (secondOfOpposite i) j := by
  decide +kernel

private theorem hexagon_opposites_not_shared : ∀ i j,
    ¬(hexagonAdj (firstOfOpposite i) j ∧ hexagonAdj (secondOfOpposite i) j) := by
  decide +kernel

private theorem hexagon_distinct_pairs : ∀ i j,
    firstOfOpposite i = firstOfOpposite j ∨ firstOfOpposite i = secondOfOpposite j → i = j := by
  decide +kernel

/-- In a maximal triangle-free graph, the three opposite pairs of an induced
hexagon have distinct witnesses outside the hexagon. Each witness sees just
its own pair among the six vertices. -/
theorem exists_hexagon_opposite_witnesses {V : Type*} (G : SimpleGraph V)
    (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (e : Fin 6 ↪ V) (he : ∀ i j, G.Adj (e i) (e j) ↔ i + 1 = j ∨ j + 1 = i) :
    ∃ f : Fin 3 ↪ V, (∀ i j, f i ≠ e j) ∧
      ∀ i j, G.Adj (f i) (e j) ↔ j.val = i.val ∨ j.val = i.val + 3 := by
  have hcommon (i : Fin 3) : ∃ x,
      G.Adj (e (firstOfOpposite i)) x ∧ G.Adj (e (secondOfOpposite i)) x :=
    exists_common_neighbor_of_maximal hmax (e.injective.ne (hexagon_opposites_distinct i).1)
      (fun h => (hexagon_opposites_distinct i).2 ((he _ _).mp h))
  choose f hfirst hsecond using hcommon
  have hf (i j) : G.Adj (f i) (e j) ↔ j = firstOfOpposite i ∨ j = secondOfOpposite i := by
    constructor
    · intro h
      by_contra! hne
      obtain hf' | hs' := hexagon_opposites_cover i j hne.1 hne.2
      · have hbad := (he _ _).mpr hf'
        exact G.isIndepSet_neighborSet_of_triangleFree hmax.1 (f i)
          (hfirst i).symm h hbad.ne hbad
      · have hbad := (he _ _).mpr hs'
        exact G.isIndepSet_neighborSet_of_triangleFree hmax.1 (f i)
          (hsecond i).symm h hbad.ne hbad
    · rintro (rfl | rfl)
      · exact (hfirst i).symm
      · exact (hsecond i).symm
  have hinj : Function.Injective f := by
    intro i j h
    have hadj : G.Adj (f j) (e (firstOfOpposite i)) := h ▸ (hfirst i).symm
    exact hexagon_distinct_pairs i j ((hf j _).mp hadj)
  refine ⟨⟨f, hinj⟩, ?_, ?_⟩
  · intro i j h
    exact hexagon_opposites_not_shared i j
      ⟨(he _ _).mp (h ▸ hfirst i), (he _ _).mp (h ▸ hsecond i)⟩
  · intro i j
    change G.Adj (f i) (e j) ↔ _
    rw [hf]
    fin_cases i <;> fin_cases j <;> decide +kernel

/-- Every vertex of a maximal triangle-free graph covers the graph in two
steps. Counting the first step and excluding its repeated starting vertex
gives the order bound in terms of its degree and the maximum degree. -/
theorem card_le_one_add_degree_mul_of_maximal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (D : ℕ) (hd : ∀ x, G.degree x ≤ D) (v : V) :
    Fintype.card V ≤ 1 + G.degree v * D := by
  let S := G.neighborFinset v
  let T (x : V) := (G.neighborFinset x).erase v
  have hT (x : V) (hx : x ∈ S) : (T x).card ≤ D - 1 := by
    have h : v ∈ G.neighborFinset x :=
      (G.mem_neighborFinset x v).mpr ((G.mem_neighborFinset v x).mp hx).symm
    rw [show T x = (G.neighborFinset x).erase v from rfl, card_erase_of_mem h,
      G.card_neighborFinset_eq_degree]
    exact Nat.sub_le_sub_right (hd x) _
  have hcover : (univ : Finset V) = insert v S ∪ S.biUnion T := by
    ext x
    simp only [mem_univ, true_iff, mem_union, mem_insert, mem_biUnion]
    by_cases hx : x = v
    · exact Or.inl (Or.inl hx)
    by_cases h : G.Adj v x
    · exact Or.inl (Or.inr ((G.mem_neighborFinset v x).mpr h))
    obtain ⟨y, hvy, hxy⟩ := exists_common_neighbor_of_maximal hmax (Ne.symm hx) h
    exact Or.inr ⟨y, (G.mem_neighborFinset v y).mpr hvy,
      mem_erase.mpr ⟨hx, (G.mem_neighborFinset y x).mpr hxy.symm⟩⟩
  have h0 : v ∉ S := by simp [S]
  have hsize : S.card = G.degree v := G.card_neighborFinset_eq_degree v
  calc
    Fintype.card V = (univ : Finset V).card := card_univ.symm
    _ = (insert v S ∪ S.biUnion T).card := congrArg Finset.card hcover
    _ ≤ (insert v S).card + ∑ x ∈ S, (T x).card :=
      (card_union_le _ _).trans (Nat.add_le_add_left card_biUnion_le _)
    _ ≤ (G.degree v + 1) + G.degree v * (D - 1) := by
      rw [card_insert_of_notMem h0, hsize]
      have hb := sum_le_sum (s := S) fun x hx => hT x hx
      simpa [sum_const, Nat.nsmul_eq_mul, hsize] using
        Nat.add_le_add_left hb (G.degree v + 1)
    _ = 1 + G.degree v * D := by
      by_cases hz : D = 0
      · have hzero : G.degree v = 0 := by have := hd v; omega
        simp [hz, hzero]
      · calc
          _ = 1 + G.degree v * ((D - 1) + 1) := by
            rw [mul_add, mul_one]
            ac_rfl
          _ = _ := by rw [Nat.sub_add_cancel (Nat.pos_of_ne_zero hz)]

/-- On at least twenty-three vertices of odd order, maximal triangle-free
graphs have a vertex of degree at least six. -/
theorem exists_degree_ge_six_of_large_odd_maximal {V : Type*} [Fintype V]
    (G : SimpleGraph V) (hmax : Maximal (fun K : SimpleGraph V => K.CliqueFree 3) G)
    (hn : 23 ≤ Fintype.card V) (hodd : Fintype.card V % 2 = 1) :
    ∃ v, 6 ≤ G.degree v := by
  by_contra! h
  have h5 (x : V) : G.degree x ≤ 5 := by have := h x; omega
  have hdeg (x : V) : G.degree x = 5 := by
    have := card_le_one_add_degree_mul_of_maximal G hmax 5 h5 x
    have := h5 x
    omega
  have hsum := G.sum_degrees_eq_twice_card_edges
  simp only [hdeg, sum_const, card_univ, Nat.nsmul_eq_mul] at hsum
  omega

private theorem exists_andrasfai_map_of_degree {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (d : ℕ) (hd : ∀ x, d ≤ G.degree x)
    (hbound : 10 * Fintype.card V < 29 * d) (hne : ∃ x y : V, x ≠ y) :
    ∃ k : ℕ, ∃ f : V → AndrasfaiStructure.Index k, Function.Surjective f ∧
      ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y) := by
  obtain ⟨H, hGH, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun H : SimpleGraph V => H.CliqueFree 3) G ht
  have hHd (v : V) : d ≤ H.degree v := (hd v).trans (G.degree_le_of_le hGH)
  have hHex : AndrasfaiStructure.NoHexagon H := fun a b hcross hopp =>
    no_hexagon_of_maximal_minDegree H hmax d hHd hbound a b hcross hopp
  have hsat : AndrasfaiStructure.Saturated H := fun _ _ hne hnot =>
    exists_common_neighbor_of_maximal hmax hne hnot
  obtain ⟨k, f, hf, he⟩ := AndrasfaiStructure.andrasfai_blowup_of_no_hexagon H hmax.1 hHex hsat hne
  exact ⟨k, f, hf, fun x y hx => (he x y).1 (hGH hx)⟩

private def bipartiteLabel (i : AndrasfaiStructure.Index 0) : Bool := decide (i.val = 0)

private theorem bipartiteLabel_adj :
    ∀ i j : AndrasfaiStructure.Index 0, AndrasfaiStructure.Adj i j →
      bipartiteLabel i ≠ bipartiteLabel j := by
  unfold AndrasfaiStructure.Adj
  decide +kernel

private theorem cut_of_bipartite_template {V : Type*} [Fintype V] (G : SimpleGraph V)
    (f : V → AndrasfaiStructure.Index 0)
    (hf : ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y)) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) = 0 := by
  refine ⟨fun x => bipartiteLabel (f x), ?_⟩
  have hn (x y : V) : ¬(G.Adj x y ∧ bipartiteLabel (f x) = bipartiteLabel (f y)) :=
    fun hxy => bipartiteLabel_adj _ _ (hf x y hxy.1) hxy.2
  simp [hn]

private def cycleLabel (i : AndrasfaiStructure.Index 1) : Fin 5 := Fin.ofNat 5 (3 * i.val)

private theorem cycleLabel_adj :
    ∀ i j : AndrasfaiStructure.Index 1, AndrasfaiStructure.Adj i j →
      cycleLabel i + 1 = cycleLabel j ∨ cycleLabel j + 1 = cycleLabel i := by
  unfold AndrasfaiStructure.Adj
  decide +kernel

private def translate (k : ℕ) : AndrasfaiStructure.Index (k + 2) ≃ Fin (andOrder k) :=
  finCongr (by unfold andOrder; omega)

private theorem translate_adj (k : ℕ) (i j : AndrasfaiStructure.Index (k + 2)) :
    andAdjacent (translate k i) (translate k j) ↔ AndrasfaiStructure.Adj i j := by
  unfold andAdjacent AndrasfaiStructure.Adj
  simp only [Fin.val_sub, translate, finCongr_apply, Fin.val_cast]
  have ht : andOrder k = 3 * (k + 2) + 2 := by unfold andOrder; omega
  rw [ht]

private theorem mono_loss_le_of_graph_le {V : Type*} [Fintype V] {G H : SimpleGraph V}
    (hGH : G ≤ H) (c : V → Bool) :
    (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤
      ∑ i, ∑ j, if H.Adj i j ∧ c i = c j then (1 : ℕ) else 0 := by
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases hij : G.Adj i j ∧ c i = c j
  · simp [hij, hGH hij.1]
  · simp [hij]

private theorem cut_of_andrasfai_map {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 25) (b k : ℕ)
    (f : V → AndrasfaiStructure.Index k) (hf : Function.Surjective f)
    (he : ∀ x y, G.Adj x y → AndrasfaiStructure.Adj (f x) (f y))
    (hcycle : ∀ g : V → Fin 5,
      (∀ x y, G.Adj x y → g x + 1 = g y ∨ g y + 1 = g x) →
      ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b)
    (harc : ∀ t : Fin 6, ∀ w : Fin (andOrder t.val) → ℕ,
      (∑ i, w i) = Fintype.card V → (∀ i, 0 < w i) → ∃ r, andArcLoss w r ≤ b) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 2 * b := by
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f he
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact hcycle (cycleLabel ∘ f) (fun x y hxy => cycleLabel_adj _ _ (he x y hxy))
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hsize : andOrder t ≤ Fintype.card V := by
    simpa using Fintype.card_le_of_surjective g hg
  let j : Fin 6 := ⟨t, by unfold andOrder at hsize; omega⟩
  exact exists_cut_of_andrasfai_map_of_weighted_cut j G b g hg
    (fun x y hxy => (translate_adj t _ _).2 (he x y hxy)) (harc j)

private theorem weightedCut23 (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 23) (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss w r ≤ 19 := by
  by_cases hk0 : k = 0
  · subst k
    exact exists_andArcLoss_le_fin23_eight w hw hpos
  by_cases hk1 : k = 1
  · subst k
    exact ArcEleven.andArcLoss_eleven_fin23 w hw hpos
  exact exists_andArcLoss_le_fin23_of_fourteen k (by omega) w hw hpos

private theorem weightedCut25 (k : Fin 6) (w : Fin (andOrder k.val) → ℕ)
    (hw : ∑ i, w i = 25) (hpos : ∀ i, 0 < w i) : ∃ r, andArcLoss w r ≤ 25 := by
  by_cases hk0 : k = 0
  · subst k
    exact exists_andArcLoss_le_fin25_eight w hw hpos
  by_cases hk1 : k = 1
  · subst k
    exact ArcEleven.andArcLoss_eleven_fin25 w hw hpos
  exact exists_andArcLoss_le_fin25_of_fourteen k (by omega) w hw hpos

/-- A sparse graph on twenty-three vertices has the required cut whenever it
has a maximal triangle-free completion with no induced hexagon. -/
theorem sparse23_of_maximal_noHexagon (G H : SimpleGraph (Fin 23)) (hGH : G ≤ H)
    (hmax : Maximal (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) H)
    (hno : AndrasfaiStructure.NoHexagon H) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  have hsat : AndrasfaiStructure.Saturated H := fun _ _ hne hnot =>
    exists_common_neighbor_of_maximal hmax hne hnot
  obtain ⟨k, f, hf, he⟩ :=
    AndrasfaiStructure.andrasfai_blowup_of_no_hexagon H hmax.1 hno hsat ⟨0, 1, by decide⟩
  exact cut_of_andrasfai_map G (by decide) 19 k f hf (fun x y hxy => (he x y).1 (hGH hxy))
    (fun g hg => exists_cut_of_pentagon_map_edges G g hg 19 (by omega))
    (fun j w hw => weightedCut23 j w (by simpa using hw))

/-- A graph on twenty-five vertices has the required cut whenever it has a
maximal triangle-free completion with no induced hexagon. -/
theorem cut25_of_maximal_noHexagon (G H : SimpleGraph (Fin 25)) (hGH : G ≤ H)
    (hmax : Maximal (fun K : SimpleGraph (Fin 25) => K.CliqueFree 3) H)
    (hno : AndrasfaiStructure.NoHexagon H) :
    ∃ c : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 50 := by
  have hsat : AndrasfaiStructure.Saturated H := fun _ _ hne hnot =>
    exists_common_neighbor_of_maximal hmax hne hnot
  obtain ⟨k, f, hf, he⟩ :=
    AndrasfaiStructure.andrasfai_blowup_of_no_hexagon H hmax.1 hno hsat ⟨0, 1, by decide⟩
  exact cut_of_andrasfai_map G (by decide) 25 k f hf (fun x y hxy => (he x y).1 (hGH hxy))
    (fun g hg => exists_cut_of_pentagon_map_order G g hg (by decide))
    (fun j w hw => weightedCut25 j w (by simpa using hw))

/-- The sparse 23-vertex bound for any graph contained in a triangle-free
graph of minimum degree at least eight. -/
theorem sparse23_of_subgraph_minDegree_eight (G H : SimpleGraph (Fin 23))
    (hGH : G ≤ H) (ht : H.CliqueFree 3)
    (hd : ∀ x, 8 ≤ H.degree x) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  obtain ⟨k, f, hf, he⟩ :=
    exists_andrasfai_map_of_degree H ht 8 hd (by decide) ⟨0, 1, by decide⟩
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f fun x y hx => he x y (hGH hx)
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact exists_cut_of_pentagon_map_edges G (cycleLabel ∘ f)
      (fun x y hx => cycleLabel_adj _ _ (he x y (hGH hx))) 19 (by omega)
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hEg (x y : Fin 23) (hxy : H.Adj x y) : andAdjacent (g x) (g y) :=
    (translate_adj t _ _).2 (he x y hxy)
  have hb := andrasfai_degree_bound t H 8 g hg hEg hd
  change (3 * t + 8) * 8 ≤ (t + 3) * 23 at hb
  let s : Fin 6 := ⟨t, by omega⟩
  obtain ⟨c, hc⟩ := exists_cut_of_andrasfai_map s H g hg hEg hd
  exact ⟨c, (mono_loss_le_of_graph_le hGH c).trans hc⟩

theorem sparse23_of_minDegree_eight (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (hd : ∀ x, 8 ≤ G.degree x) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 :=
  sparse23_of_subgraph_minDegree_eight G G le_rfl ht hd hE

/-- The remaining sparse case can be expressed entirely on maximal graphs
with a vertex of degree at most seven. -/
theorem sparse23_of_maximal_low_degree
    (hLow : ∀ H : SimpleGraph (Fin 23),
      Maximal (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) H →
      (∃ v, H.degree v ≤ 7) →
      ∃ c : Fin 23 → Bool,
        (∑ x, ∑ y, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38)
    (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  obtain ⟨H, hGH, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) G ht
  by_cases h : ∀ v, 8 ≤ H.degree v
  · exact sparse23_of_subgraph_minDegree_eight G H hGH hmax.1 h hE
  · push Not at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨c, hc⟩ := hLow H hmax ⟨v, by omega⟩
    exact ⟨c, (mono_loss_le_of_graph_le hGH c).trans hc⟩

theorem sparse23_of_maximal_with_hexagon
    (hLow : ∀ H : SimpleGraph (Fin 23),
      Maximal (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) H →
      (∃ v, H.degree v ≤ 7) → ¬AndrasfaiStructure.NoHexagon H →
      ∃ c : Fin 23 → Bool,
        (∑ x, ∑ y, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38)
    (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3) (hE : G.edgeFinset.card ≤ 99) :
    ∃ c : Fin 23 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 38 := by
  obtain ⟨H, hGH, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun K : SimpleGraph (Fin 23) => K.CliqueFree 3) G ht
  by_cases hno : AndrasfaiStructure.NoHexagon H
  · exact sparse23_of_maximal_noHexagon G H hGH hmax hno hE
  · by_cases h : ∀ v, 8 ≤ H.degree v
    · exact sparse23_of_subgraph_minDegree_eight G H hGH hmax.1 h hE
    · push Not at h
      obtain ⟨v, hv⟩ := h
      obtain ⟨c, hc⟩ := hLow H hmax ⟨v, by omega⟩ hno
      exact ⟨c, (mono_loss_le_of_graph_le hGH c).trans hc⟩

theorem cut25_of_maximal_with_hexagon
    (hHex : ∀ H : SimpleGraph (Fin 25),
      Maximal (fun K : SimpleGraph (Fin 25) => K.CliqueFree 3) H →
      ¬AndrasfaiStructure.NoHexagon H →
      ∃ c : Fin 25 → Bool,
        (∑ x, ∑ y, if H.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 50)
    (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3) :
    ∃ c : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 50 := by
  obtain ⟨H, hGH, hmax⟩ :=
    @Finite.exists_le_maximal _ _ _ (fun K : SimpleGraph (Fin 25) => K.CliqueFree 3) G ht
  by_cases hno : AndrasfaiStructure.NoHexagon H
  · exact cut25_of_maximal_noHexagon G H hGH hmax hno
  · obtain ⟨c, hc⟩ := hHex H hmax hno
    exact ⟨c, (mono_loss_le_of_graph_le hGH c).trans hc⟩

/-- The 25-vertex bound for every graph of minimum degree at least nine. -/
theorem cut25_of_minDegree_nine (G : SimpleGraph (Fin 25)) (ht : G.CliqueFree 3)
    (hd : ∀ x, 9 ≤ G.degree x) :
    ∃ c : Fin 25 → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 50 := by
  obtain ⟨k, f, hf, he⟩ :=
    exists_andrasfai_map_of_degree G ht 9 hd (by decide) ⟨0, 1, by decide⟩
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f he
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact exists_cut_of_pentagon_map_order G (cycleLabel ∘ f)
      (fun x y hx => cycleLabel_adj _ _ (he x y hx)) (by decide)
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hEg (x y : Fin 25) (hxy : G.Adj x y) : andAdjacent (g x) (g y) :=
    (translate_adj t _ _).2 (he x y hxy)
  have hb := andrasfai_degree_bound t G 9 g hg hEg hd
  change (3 * t + 8) * 9 ≤ (t + 3) * 25 at hb
  let s : Fin 2 := ⟨t, by omega⟩
  obtain ⟨c, hc⟩ := exists_cut_of_andrasfai_map_fin25 s G g hg hEg hd
  exact ⟨c, by omega⟩

/-- A triangle-free graph of order 22 and minimum degree at least eight
has a cut losing at most 16 edges. -/
theorem cut22_of_minDegree_eight {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ht : G.CliqueFree 3) (hcard : Fintype.card V = 22) (hd : ∀ x, 8 ≤ G.degree x) :
    ∃ c : V → Bool, (∑ x, ∑ y, if G.Adj x y ∧ c x = c y then (1 : ℕ) else 0) ≤ 32 := by
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by rw [hcard]; decide)
  obtain ⟨k, f, hf, he⟩ :=
    exists_andrasfai_map_of_degree G ht 8 hd (by rw [hcard]; decide) (exists_pair_ne V)
  by_cases hk0 : k = 0
  · subst k
    obtain ⟨c, hc⟩ := cut_of_bipartite_template G f he
    exact ⟨c, by omega⟩
  by_cases hk1 : k = 1
  · subst k
    exact exists_cut_of_pentagon_map_card22 G (cycleLabel ∘ f)
      (fun x y hx => cycleLabel_adj _ _ (he x y hx)) hcard.le
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, k = t + 2 := ⟨k - 2, by omega⟩
  let g := translate t ∘ f
  have hg : Function.Surjective g := (translate t).surjective.comp hf
  have hEg (x y : V) (hxy : G.Adj x y) : andAdjacent (g x) (g y) :=
    (translate_adj t _ _).2 (he x y hxy)
  have hb := andrasfai_degree_bound t G 8 g hg hEg hd
  rw [hcard] at hb
  change (3 * t + 8) * 8 ≤ (t + 3) * 22 at hb
  let s : Fin 2 := ⟨t, by omega⟩
  exact exists_cut_of_andrasfai_map_card22 s G hcard g hg hEg hd

private noncomputable def mono {V : Type*} (G : SimpleGraph V) (c : V → Bool) (x y : V) : ℕ :=
  if G.Adj x y ∧ c x = c y then 1 else 0

private theorem decompose_at_vertex {V : Type*} [Fintype V] [DecidableEq V]
    (a : V → V → ℕ) (x : V)
    (hs : ∀ i j, a i j = a j i) (hd : a x x = 0) :
    (∑ i, ∑ j, a i j) =
      (∑ i ∈ univ.erase x, ∑ j ∈ univ.erase x, a i j) +
        2 * ∑ j ∈ univ.erase x, a x j := by
  let U := (univ : Finset V).erase x
  have hx : x ∉ U := notMem_erase _ _
  have hu : insert x U = univ := insert_erase (mem_univ x)
  calc
    (∑ i, ∑ j, a i j) = ∑ i ∈ insert x U, ∑ j ∈ insert x U, a i j := by rw [hu]
    _ = (∑ i ∈ U, ∑ j ∈ U, a i j) + 2 * ∑ j ∈ U, a x j := by
      simp only [sum_insert hx, hd, zero_add, sum_add_distrib]
      conv_lhs =>
        enter [2, 1, 2, i]
        rw [hs i x]
      rw [two_mul]
      ac_rfl

/-- A single vertex of degree at most seven can be reinserted into the
order-22 high-minimum-degree cut at a cost of at most three edges. -/
theorem sparse23_of_delete_to_minDegree_eight (G : SimpleGraph (Fin 23)) (ht : G.CliqueFree 3)
    (x : Fin 23) (hd : G.degree x ≤ 7)
    (hrest : ∀ y, 8 ≤ (G.induce ((univ.erase x : Finset (Fin 23)) : Set (Fin 23))).degree y) :
    ∃ c : Fin 23 → Bool, (∑ i, ∑ j, if G.Adj i j ∧ c i = c j then (1 : ℕ) else 0) ≤ 38 := by
  let U := (univ : Finset (Fin 23)).erase x
  let K := G.induce (U : Set (Fin 23))
  have hcard : Fintype.card ↥(U : Set (Fin 23)) = 22 := by
    simp [U]
  have hK : K.CliqueFree 3 := (G.cliqueFree_induce_iff (U : Set (Fin 23)) 3).2
    (fun s _ hs => ht s hs)
  obtain ⟨c, hc⟩ := cut22_of_minDegree_eight K hK hcard hrest
  let extend (b : Bool) (y : Fin 23) := if hy : y ∈ U then c ⟨y, hy⟩ else b
  let cost (b : Bool) := ∑ j ∈ U, mono G (extend b) x j
  have hsum : cost false + cost true = G.degree x := by
    unfold cost
    rw [← sum_add_distrib]
    have hrow : (∑ y ∈ U, if G.Adj x y then (1 : ℕ) else 0) = G.degree x := by
      rw [← G.card_neighborFinset_eq_degree, sum_boole]
      simp only [Nat.cast_id]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter, U, mem_erase, mem_univ, and_true, SimpleGraph.mem_neighborFinset]
      exact ⟨And.right, fun h => ⟨h.ne.symm, h⟩⟩
    rw [← hrow]
    refine sum_congr rfl fun j hj => ?_
    have hnx : x ∉ U := notMem_erase _ _
    cases h : c ⟨j, hj⟩ <;> simp [extend, mono, hnx, hj, h]
  have hcut (b : Bool) :
      (∑ i ∈ U, ∑ j ∈ U, mono G (extend b) i j) ≤ 32 := by
    rw [← sum_coe_sort]
    have heq : (∑ i : ↥U, ∑ j ∈ U, mono G (extend b) i j) =
        ∑ i : ↥U, ∑ j : ↥U, mono K c i j := by
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_coe_sort]
      refine sum_congr rfl fun j _ => ?_
      simp [mono, extend, K, i.property, j.property]
    rw [heq]
    exact hc
  have hex : ∃ b, cost b ≤ 3 := by
    by_cases h : cost false ≤ 3
    · exact ⟨false, h⟩
    · exact ⟨true, by omega⟩
  obtain ⟨b, hb⟩ := hex
  refine ⟨extend b, ?_⟩
  change (∑ i, ∑ j, mono G (extend b) i j) ≤ 38
  rw [decompose_at_vertex _ x
    (fun i j => by simp [mono, G.adj_comm i j, eq_comm (a := extend b i)])
    (by simp [mono])]
  have ha := hcut b
  change (∑ i ∈ U, ∑ j ∈ U, mono G (extend b) i j) + 2 * cost b ≤ 38
  omega

end Erdos23Catalogue
