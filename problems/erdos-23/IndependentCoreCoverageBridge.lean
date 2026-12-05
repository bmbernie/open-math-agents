import IndependentCoreSharp
import IndependentCoreGraphLayout
import IndependentCoreLocalSwitch
import IndependentCoreWord

/-! Reduce a sharp core in the original graph to a generated numbered layout. -/

namespace N5Reduction

open Finset SimpleGraph Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout
open IndependentCoreSlope
open scoped Classical

private theorem numbered_tail {β : Type*} {t : ℕ} {words : List ℕ}
    (B : SimpleGraph β) (tf : B.CliqueFree 3) (J : Finset β) (cardinality : J.card = t)
    (covered : Covers t 0 words) :
    ∃ word ∈ words, ∃ label : Fin t ≃ ↥J, ∀ i j,
      matrix t word i j = decide (B.Adj (label i) (label j)) := by
  classical
  let first : Fin t ≃ ↥J := (Fintype.equivFinOfCardEq (by simp [cardinality])).symm
  let tail : AdjMatrix t := fun i j => decide (B.Adj (first i) (first j))
  have symm : Symmetric tail := by intro i j; simp [tail, B.adj_comm (first i) (first j)]
  have loops : Loopless tail := by intro i; simp [tail]
  have tri : TriangleFree tail := by
    intro i j k hij hjk
    apply decide_eq_false
    intro hik
    exact tf {(first i : β), (first j : β), (first k : β)}
      (is3Clique_triple_iff.mpr ⟨of_decide_eq_true hij, hik, of_decide_eq_true hjk⟩)
  obtain ⟨word, hw, _, reorder, same⟩ := covered tail symm loops tri (by simp)
  refine ⟨word, hw, reorder.trans first, ?_⟩
  intro i j
  exact (congrFun (congrFun same i) j).symm

theorem graphProfilePenalty_induce (G : SimpleGraph V) (T : Finset V) (a : V)
    (I : Finset ↑(↑T : Set V)) (exactly : ∀ y, y ∈ I ↔ G.Adj a y) :
    graphProfilePenalty (G.induce (T : Set V)) I = coreNeighborhoodPenalty G T a := by
  let U := ↑(↑T : Set V)
  have filterCard (Q : V → Prop) [DecidablePred Q] :
      (I.filter (fun y => Q y.val)).card = ((coreProfile G T a).filter Q).card := by
    let v : U ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
    rw [← card_map v]
    congr 1
    ext y
    constructor
    · intro h
      obtain ⟨z, hz, rfl⟩ := mem_map.mp h
      exact mem_filter.mpr
        ⟨mem_filter.mpr ⟨z.2, (exactly z).mp (mem_filter.mp hz).1⟩, (mem_filter.mp hz).2⟩
    · intro h
      obtain ⟨hp, hQ⟩ := mem_filter.mp h
      obtain ⟨hT, ha⟩ := mem_filter.mp hp
      let z : U := ⟨y, hT⟩
      exact mem_map.mpr ⟨z, mem_filter.mpr ⟨(exactly z).mpr ha, hQ⟩, rfl⟩
  let count (r : V) := min (((coreProfile G T a).filter (G.Adj r)).card)
    (((coreProfile G T a).filter fun x => ¬ G.Adj r x).card)
  calc
    _ = ∑ r : U, count r := by
      unfold graphProfilePenalty
      apply sum_congr rfl
      intro r _
      change min ((I.filter fun y => G.Adj r y.val).card)
        ((I.filter fun y => ¬ G.Adj r y.val).card) = count r
      unfold count
      rw [filterCard (G.Adj r), filterCard (fun y => ¬ G.Adj r y)]
    _ = _ := (sum_subtype T (fun _ => Iff.rfl) count).symm

theorem induced_core_degree_le (G : SimpleGraph V) (T : Finset V) (x : ↑(↑T : Set V)) :
    (G.induce (T : Set V)).degree x ≤ G.degree x := by
  have induced : (G.induce (T : Set V)).degree x = ∑ y ∈ T, w G x y := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, card_filter]
    exact (sum_subtype T (fun _ => Iff.rfl) (w G x)).symm
  have full : G.degree x = ∑ y, w G x y := by
    rw [← G.card_neighborFinset_eq_degree, G.neighborFinset_eq_filter, card_filter]
    rfl
  rw [induced, full]
  exact sum_le_sum_of_subset (subset_univ T)

set_option maxHeartbeats 1000000 in
/-- A bad cut instance with twelve independent vertices has a generated sharp layout. -/
theorem independentCore_generated {words7 words9 : List ℕ}
    (cover7 : Covers 7 0 words7) (cover9 : Covers 9 0 words9)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let B := G.induce (Sᶜ : Finset V)
    let e := B.edgeFinset.card
    ∃ (h t tailWord : ℕ) (profiles : List ℕ),
      ((h = 4 ∧ t = 9 ∧ tailWord ∈ words9) ∨ (h = 6 ∧ t = 7 ∧ tailWord ∈ words7)) ∧
      candidateProfile e h (e - orderedEdges (matrix t tailWord) / 2) ∧
      profiles ∈ sharpAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2) ∧
      (∀ bound, (∑ x, B.degree x ^ 2) ≤ bound →
        profiles ∈ cappedAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2)
          bound) ∧
      ∃ label : Fin (h + t) ≃ ↥(Sᶜ : Finset V), ∀ i j,
        decide (G.Adj (label i) (label j)) =
          attachedCore (h := h) (matrix t tailWord) (fun k => listProfile profiles k.val) i j := by
  classical
  let T := Sᶜ
  let U := ↥T
  let B := G.induce (T : Set V)
  let e := B.edgeFinset.card
  obtain ⟨sharpD, a, _, I, exactI, shape, sharpPenalty⟩ :=
    independentCore_sharp G S size tf ind cap minDegree bad
  change sharpCore e (∑ x, B.degree x ^ 2) at sharpD
  have samePenalty : graphProfilePenalty B I = coreNeighborhoodPenalty G T a :=
    graphProfilePenalty_induce G T a I exactI
  have sharpL : ¬ slopeInequality e (∑ x, B.degree x ^ 2) 3 2 I.card (graphProfilePenalty B I) := by
    simpa only [samePenalty] using sharpPenalty
  have order : Fintype.card U = 13 := by simp [U, T, size]
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y := by
    intro x hx y hy adj
    exact tf {a, (x : V), (y : V)} (is3Clique_triple_iff.mpr
      ⟨(exactI x).mp hx, (exactI y).mp hy, adj⟩)
  have capB (x : U) : B.degree x ≤ 9 := (induced_core_degree_le G T x).trans (cap x)
  have branch {h t : ℕ} {words : List ℕ} (hi : I.card = h) (hr : Iᶜ.card = t) (even : h % 2 = 0)
      (covered : Covers t 0 words) (tag : ∀ w ∈ words,
        (h = 4 ∧ t = 9 ∧ w ∈ words9) ∨ (h = 6 ∧ t = 7 ∧ w ∈ words7)) :
      ∃ (h t tailWord : ℕ) (profiles : List ℕ),
        ((h = 4 ∧ t = 9 ∧ tailWord ∈ words9) ∨ (h = 6 ∧ t = 7 ∧ tailWord ∈ words7)) ∧
        candidateProfile e h (e - orderedEdges (matrix t tailWord) / 2) ∧
        profiles ∈ sharpAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2) ∧
        (∀ bound, (∑ x, B.degree x ^ 2) ≤ bound →
          profiles ∈ cappedAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2)
            bound) ∧
        ∃ label : Fin (h + t) ≃ ↥(Sᶜ : Finset V), ∀ i j,
          decide (G.Adj (label i) (label j)) =
            attachedCore (h := h) (matrix t tailWord) (fun k => listProfile profiles k.val) i j := by
    let Ilabel : Fin h ≃ ↥I := (Fintype.equivFinOfCardEq (by simp [hi])).symm
    obtain ⟨word, hw, tailLabel, tailAdj⟩ := numbered_tail B tfB Iᶜ hr covered
    obtain ⟨K_eq, profiles, sharp, squares, _, _, label, same⟩ :=
      graph_sharp_assignment B I Ilabel tailLabel (matrix t word) tailAdj tfB indI capB sharpD
        (hi ▸ sharpL)
    have candidate : candidateProfile e h (e - orderedEdges (matrix t word) / 2) := by
      rw [K_eq, ← hi]
      exact shape
    refine ⟨h, t, word, List.ofFn profiles, tag word hw, candidate, sharpAssignment_mem even sharp,
      fun bound hb => sharpAssignment_mem_capped even sharp (squares.trans_le hb), label, ?_⟩
    have read : (fun k : Fin t => listProfile (List.ofFn profiles) k.val) = profiles := by
      funext k
      simp [listProfile, k.isLt]
    intro i j
    rw [read]
    exact same i j
  have sizes : I.card = 4 ∨ I.card = 6 := by
    unfold candidateProfile at shape
    omega
  rcases sizes with h4 | h6
  · have tailSize : Iᶜ.card = 9 := by
      rw [card_compl]
      change Fintype.card U - I.card = 9
      rw [order, h4]
    exact branch h4 tailSize (by decide) cover9
      (fun w hw => Or.inl ⟨rfl, rfl, hw⟩)
  · have tailSize : Iᶜ.card = 7 := by
      rw [card_compl]
      change Fintype.card U - I.card = 7
      rw [order, h6]
    exact branch h6 tailSize (by decide) cover7
      (fun w hw => Or.inr ⟨rfl, rfl, hw⟩)

/-- The generated layout also gives the standard graph word for the core. -/
theorem independentCore_word_generated {words7 words9 : List ℕ}
    (cover7 : Covers 7 0 words7) (cover9 : Covers 9 0 words9)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let B := G.induce (Sᶜ : Finset V)
    let e := B.edgeFinset.card
    ∃ (h t tailWord : ℕ) (profiles : List ℕ),
      ((h = 4 ∧ t = 9 ∧ tailWord ∈ words9) ∨ (h = 6 ∧ t = 7 ∧ tailWord ∈ words7)) ∧
      candidateProfile e h (e - orderedEdges (matrix t tailWord) / 2) ∧
      profiles ∈ sharpAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2) ∧
      (∀ bound, (∑ x, B.degree x ^ 2) ≤ bound →
        profiles ∈ cappedAssignments h (matrix t tailWord) e (e - orderedEdges (matrix t tailWord) / 2)
          bound) ∧
      ∃ label : Fin 13 ≃ ↥(Sᶜ : Finset V), ∀ i j,
        decide (G.Adj (label i) (label j)) =
          matrix 13 (encodedCoreWord h t tailWord profiles) i j := by
  obtain ⟨h, t, word, profiles, which, shape, generated, capped, label, same⟩ :=
    independentCore_generated cover7 cover9 G S size tf ind cap minDegree bad
  have n : h + t = 13 := by rcases which with ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ <;> decide
  refine ⟨h, t, word, profiles, which, shape, generated, capped, (finCongr n.symm).trans label, ?_⟩
  intro i j
  have relation := same (finCongr n.symm i) (finCongr n.symm j)
  rw [← matrix_encodedCoreWord] at relation
  exact relation

private theorem tight_profile_weight {tail : AdjMatrix 9} {profiles : Fin 9 → ℕ}
    {e K : ℕ} (sharp : SharpAssignment 4 tail e K profiles)
    (small : K ≤ 17) (edges : e = 26 ∨ e = 27)
    (squares : coreSquares 4 tail profiles = tightCoreCap e) (j : Fin 9) :
    maskWeight 4 (profiles j) ≤ 2 := by
  have lower : 16 ≤ corePenalty 4 profiles := by
    have h := sharp.sharp
    rw [squares] at h
    rcases edges with rfl | rfl <;> norm_num [slopeInequality, tightCoreCap] at h <;> omega
  by_contra! wide
  have penalty : maskPenalty 4 (profiles j) + 2 ≤ maskWeight 4 (profiles j) := by
    have h := maskWeight_le_width 4 (profiles j)
    unfold maskPenalty
    omega
  have rest : (∑ i ∈ (univ : Finset (Fin 9)).erase j, maskPenalty 4 (profiles i)) ≤
      ∑ i ∈ (univ : Finset (Fin 9)).erase j, maskWeight 4 (profiles i) :=
    sum_le_sum fun _ _ => min_le_left _ _
  have singleP := sum_erase_add (s := (univ : Finset (Fin 9)))
    (fun i => maskPenalty 4 (profiles i)) (mem_univ j)
  have singleK := sum_erase_add (s := (univ : Finset (Fin 9)))
    (fun i => maskWeight 4 (profiles i)) (mem_univ j)
  change _ + _ = corePenalty 4 profiles at singleP
  rw [sharp.cross_eq] at singleK
  omega

set_option maxHeartbeats 1500000 in
/-- In the tight degree cases the entire census uses nine-vertex tails of minimum degree two. -/
theorem independentCore_tight_generated {words : List ℕ} (covered : Covers 9 0 words)
    (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (tf : G.CliqueFree 3) (ind : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minDegree : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (edges : let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
      e = 26 ∨ e = 27) :
    let e := (G.induce (Sᶜ : Finset V)).edgeFinset.card
    ∃ word ∈ words, let K := e - orderedEdges (matrix 9 word) / 2
      (∀ i : Fin 9, 2 ≤ degree (matrix 9 word) i) ∧
      (K = 16 ∨ (e = 27 ∧ K = 17)) ∧
      ∃ profiles ∈ tightAssignments (matrix 9 word) e K,
        ∃ label : Fin 13 ≃ ↥(Sᶜ : Finset V), ∀ i j,
          decide (G.Adj (label i) (label j)) = matrix 13 (encodedCoreWord 4 9 word profiles) i j := by
  let T := Sᶜ
  let U := ↑(↑T : Set V)
  let B := G.induce (T : Set V)
  let e := B.edgeFinset.card
  let D := ∑ x, B.degree x ^ 2
  change e = 26 ∨ e = 27 at edges
  obtain ⟨sharpD, a, _, I, exactI, opt, fails⟩ :=
    independentCore_sharp G S size tf ind cap minDegree bad
  change sharpCore e D at sharpD
  let K := ∑ x ∈ I, B.degree x
  change candidateProfile e I.card K at opt
  have tfB : B.CliqueFree 3 := tf.comap (Embedding.induce _).isContained
  have indI : ∀ x ∈ I, ∀ y ∈ I, ¬ B.Adj x y := by
    intro x hx y hy adj
    exact tf {a, (x : V), (y : V)}
      (is3Clique_triple_iff.mpr ⟨(exactI x).mp hx, (exactI y).mp hy, adj⟩)
  have tailSize : T.card = 13 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have order : Fintype.card U = 13 := by simp [U, tailSize]
  have bounds : (∀ x : U, 4 ≤ B.degree x) ∧
      (D = tightCoreCap e) ∧ (K ≤ 4*I.card + 1) ∧ (e = 26 → K = 4*I.card) := by
    rcases edges with edge26 | edge27
    · have regular := independentCore_26_regular G S size ind cap bad edge26
      change ∀ x : U, B.degree x = 4 at regular
      have sq : D = 208 := by simp [D, regular, tailSize]
      have sumI : K = 4*I.card := by simp [K, regular, Nat.mul_comm]
      exact ⟨fun x => (regular x).ge, by simpa [tightCoreCap, edge26] using sq,
        by omega, fun _ => sumI⟩
    · obtain ⟨degrees, adjacent, sq⟩ := independentCore_27_degree_shape G S size tf ind cap bad edge27
      change (∀ x : U, 4 ≤ B.degree x ∧ B.degree x ≤ 5) at degrees
      change (∀ x y : U, x ≠ y → B.degree x = 5 → B.degree y = 5 → B.Adj x y) at adjacent
      change D = 226 at sq
      let Q := I.filter (fun x => B.degree x = 5)
      have atMost : Q.card ≤ 1 := by
        apply Finset.card_le_one.mpr
        intro x hx y hy
        obtain ⟨hxI,hx5⟩ := mem_filter.mp hx
        obtain ⟨hyI,hy5⟩ := mem_filter.mp hy
        by_contra distinct
        exact indI x hxI y hyI (adjacent x y distinct hx5 hy5)
      have point (x : U) : B.degree x = 4 + (if B.degree x = 5 then 1 else 0) := by
        have ⟨h₁,h₂⟩ := degrees x
        split <;> omega
      have sumI : K = 4*I.card + Q.card := by
        calc
          _ = ∑ x ∈ I, (4 + if B.degree x = 5 then 1 else 0) :=
            sum_congr rfl (fun x _ => point x)
          _ = _ := by
            simp only [sum_add_distrib, sum_const, nsmul_eq_mul, Q, card_filter, Nat.mul_comm]
            rfl
      exact ⟨fun x => (degrees x).1, by simpa [tightCoreCap, edge27] using sq, by omega, by omega⟩
  obtain ⟨minCore, exactD, upperK, regularK⟩ := bounds
  have lowerK : 4*I.card ≤ K := by
    have h := sum_le_sum (s := I) (fun x _ => minCore x)
    simpa [K, Nat.mul_comm] using h
  have h4 : I.card = 4 := by
    unfold candidateProfile at opt
    omega
  have shapeK : K = 16 ∨ (e = 27 ∧ K = 17) := by
    rcases edges with edge26 | edge27
    · exact Or.inl (by have := regularK edge26; omega)
    · omega
  have smallK : K ≤ 17 := by omega
  have maxCore (x : U) : B.degree x ≤ tightDegreeCap e := by
    rcases edges with edge26 | edge27
    · have regular := independentCore_26_regular G S size ind cap bad edge26
      have hx : B.degree x = 4 := regular x
      simp [tightDegreeCap, edge26, hx]
    · have shape := (independentCore_27_degree_shape G S size tf ind cap bad edge27).1 x
      simpa [tightDegreeCap, edge27] using shape.2
  have hI : Iᶜ.card = 9 := by
    rw [card_compl]
    change Fintype.card U - I.card = 9
    rw [order,h4]
  obtain ⟨word, hw, Tlabel, tailEq⟩ := numbered_tail B tfB Iᶜ hI covered
  let Ilabel : Fin 4 ≃ ↥I := (Fintype.equivFinOfCardEq (by simp [h4])).symm
  have samePenalty : graphProfilePenalty B I = coreNeighborhoodPenalty G T a :=
    graphProfilePenalty_induce G T a I exactI
  have sharpL : ¬ slopeInequality e D 3 2 4 (graphProfilePenalty B I) := by
    simpa only [h4, samePenalty] using fails
  have capB (x : U) : B.degree x ≤ 9 := (induced_core_degree_le G T x).trans (cap x)
  obtain ⟨eqK, profiles, assignment, sqs, degs, innerDegs, label, adj⟩ :=
    graph_sharp_assignment B I Ilabel Tlabel (matrix 9 word) tailEq tfB indI capB sharpD sharpL
  have sameK : e - orderedEdges (matrix 9 word) / 2 = K := eqK
  have tightK : e - orderedEdges (matrix 9 word) / 2 ≤ 17 := sameK.trans_le smallK
  have weights := tight_profile_weight assignment tightK edges (sqs.trans exactD)
  refine ⟨word, hw, ?_, by rwa [sameK], List.ofFn profiles, ?_, label, ?_⟩
  · intro j
    have w := weights j
    have deg := (degs j).symm ▸ minCore (Tlabel j)
    change 4 ≤ degree (matrix 9 word) j + maskWeight 4 (profiles j) at deg
    omega
  · apply sharpAssignment_mem_tight assignment weights
    · intro i
      obtain ⟨x, eq⟩ := innerDegs i
      rw [eq]
      exact ⟨minCore x, maxCore x⟩
    · exact fun j => (degs j).symm ▸ minCore (Tlabel j)
    · exact fun j => (degs j).symm ▸ maxCore (Tlabel j)
  · intro i j
    change _ = matrix (4+9) (encodedCoreWord 4 9 word (List.ofFn profiles)) i j
    rw [matrix_encodedCoreWord 4 9 word (List.ofFn profiles)]
    have read : (fun k : Fin 9 => listProfile (List.ofFn profiles) k.val) = profiles := by
      funext k
      simp only [listProfile, List.getElem?_ofFn, k.isLt, dif_pos, Option.getD_some]
    rw [read]
    exact adj i j

end N5Reduction
