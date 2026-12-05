import IndependentCoreNeighborhoodCuts
import IndependentCoreUpper

/-! Reduce twelve-vertex independent sets to the sharp thirteen-vertex cores. -/

namespace N5Reduction

open Finset SimpleGraph IndependentCoreSlope
open scoped Classical

theorem independentCore_sharp (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (ht : G.CliqueFree 3) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minimum : G.edgeFinset.card ≤ 100 → ∀ x, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let T := Sᶜ
    let B := G.induce (T : Set V)
    let e := B.edgeFinset.card
    let D := ∑ x, B.degree x ^ 2
    sharpCore e D ∧ ∃ a ∈ S, ∃ I : Finset ↑(↑T : Set V),
      (∀ y : ↑(↑T : Set V), y ∈ I ↔ G.Adj a y) ∧
      candidateProfile e I.card (∑ y ∈ I, B.degree y) ∧
      ¬ slopeInequality e D 3 2 I.card (coreNeighborhoodPenalty G T a) := by
  let T := Sᶜ
  let U := ↑(↑T : Set V)
  let B := G.induce (T : Set V)
  let e := B.edgeFinset.card
  let D := ∑ x, B.degree x ^ 2
  let I (a : V) : Finset U := univ.filter fun y => G.Adj a y
  let K (a : V) := ∑ y ∈ I a, B.degree y
  have thirteen : T.card = 13 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have order : Fintype.card U = 13 := by simp [U, thirteen]
  have reindex (f : V → ℕ) : (∑ x : U, f x) = ∑ x ∈ T, f x :=
    (sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl) f).symm
  have htB : B.CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  have degreeCore (y : U) : B.degree y = ∑ z ∈ T, w G y z := by
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact reindex (w G y)
  have coreTotal : total (w G) T = 2 * e := by
    rw [show 2 * e = ∑ x, B.degree x from B.sum_degrees_eq_twice_card_edges.symm]
    simp only [degreeCore]
    exact (reindex fun y => ∑ z ∈ T, w G y z).symm
  have he : 26 ≤ e := by
    have h := coreProfile_loss G S independent bad (fun _ => 0)
    have h' : 52 ≤ total (w G) T := by simpa [T, loss, total, mono, w] using h
    omega
  have he' : e ≤ 42 := by
    have h := htB.card_edgeFinset_le (r := 2)
    change e ≤ _ at h
    norm_num [order, thirteen] at h
    exact h
  have coreCard (a : V) : (I a).card = (coreProfile G T a).card := by
    simp only [I, coreProfile, card_filter]
    exact reindex fun y => if G.Adj a y then 1 else 0
  have bounded : (∑ x ∈ S, (I x).card) + 2 * e ≤ 117 := by
    have h := independentCore_capacity G S 9 cap
    change (∑ x ∈ S, (coreProfile G T x).card) + total (w G) T ≤ T.card * 9 at h
    simpa only [← coreCard, coreTotal, thirteen] using h
  have whole : 2 * (∑ x ∈ S, (I x).card) + 2 * e = 2 * G.edgeFinset.card := by
    have h := coreProfile_edge_count G S independent
    change 2 * (∑ x ∈ S, (coreProfile G T x).card) + total (w G) T = _ at h
    simpa only [← coreCard, coreTotal] using h
  have capacity : ∑ x ∈ S, (I x).card ≤ 117 - 2 * e := by omega
  have low : G.edgeFinset.card ≤ 100 := by omega
  have hsize (a : V) (ha : a ∈ S) : (I a).card = G.degree a := by
    rw [coreCard, ← G.card_neighborFinset_eq_degree]
    congr 1
    ext y
    simp only [coreProfile, mem_filter, T, mem_compl, mem_neighborFinset]
    exact ⟨And.right, fun hadj => ⟨fun hy => independent a ha y hy hadj, hadj⟩⟩
  have hD : minimumSquares 13 (2 * e) ≤ D := by
    have h := minimumSquares_le (univ : Finset U) (fun x => B.degree x)
    rwa [card_univ, order, B.sum_degrees_eq_twice_card_edges] at h
  have even : D % 2 = 0 := by
    have h := sum_squares_mod_two (univ : Finset U) (fun x => B.degree x)
    rw [B.sum_degrees_eq_twice_card_edges] at h
    change D % 2 = (2 * e) % 2 at h
    exact h.trans (by omega)
  have allowed (a : V) (ha : a ∈ S) :
      profileAllowed e D (I a).card (K a) ∧
        coreNeighborhoodPenalty G T a ≤ profilePenalty (I a).card (K a) := by
    let P := I a
    have indP : ∀ y ∈ P, ∀ z ∈ P, ¬ B.Adj y z := by
      intro y hy z hz hyz
      exact ht {a,(y : V),(z : V)} (is3Clique_triple_iff.mpr
        ⟨(mem_filter.mp hy).2, (mem_filter.mp hz).2, hyz⟩)
    have cards : Pᶜ.card = 13 - P.card := by rw [card_compl, order]
    have h4 : 4 ≤ P.card := (minimum low a).trans_eq (hsize a ha).symm
    have h9 : P.card ≤ 9 := (hsize a ha).trans_le (cap a)
    have ⟨hK, rem⟩ := Erdos23Catalogue.independent_incidence_bound B htB P indP (by omega)
    have ⟨cross, penalty⟩ := Erdos23Catalogue.independent_neighborhood_penalty B P indP
    have totalD := sum_add_sum_compl P (fun x => B.degree x)
    rw [B.sum_degrees_eq_twice_card_edges] at totalD
    have rest : (∑ y ∈ Pᶜ, B.degree y) = 2 * e - K a := by
      change K a + (∑ y ∈ Pᶜ, B.degree y) = 2 * e at totalD
      omega
    have degSq := sum_add_sum_compl P (fun y => B.degree y ^ 2)
    have lowerD := Nat.add_le_add (minimumSquares_le P (fun x => B.degree x)) (minimumSquares_le Pᶜ (fun x => B.degree x))
    rw [rest, cards, degSq] at lowerD
    rw [cards] at rem cross penalty
    refine ⟨⟨h4, h9, hK, cross, rem, lowerD⟩, ?_⟩
    have extended :
        coreNeighborhoodPenalty G T a =
          ∑ r : U, min ((P.filter (B.Adj r)).card)
            (P.card - (P.filter (B.Adj r)).card) := by
      unfold coreNeighborhoodPenalty
      rw [← reindex]
      apply sum_congr rfl
      intro r _
      have same :
          ((coreProfile G T a).filter (G.Adj r)).card = (P.filter (B.Adj r)).card := by
        change ((T.filter (G.Adj a)).filter (G.Adj r)).card =
          ((univ.filter (fun y : U => G.Adj a y)).filter (B.Adj r)).card
        rw [filter_filter, filter_filter, card_filter, card_filter]
        exact (reindex fun y => if G.Adj a y ∧ G.Adj r y then 1 else 0).symm
      have split := card_filter_add_card_filter_not (G.Adj r) (s := coreProfile G T a)
      rw [same, ← coreCard] at split
      change _ + _ = P.card at split
      congr 1
      change _ = P.card - _
      omega
    rw [extended]
    exact penalty
  have lower := coreNeighborhoodPenalty_lower G S size ht independent bad
  have hSharp := sharp_of_profiles S size he he' hD even (fun a => (I a).card) K
    (coreNeighborhoodPenalty G T) capacity lower (fun a ha => (allowed a ha).1) (fun a ha => (allowed a ha).2)
  obtain ⟨sharp, a, ha, hprof, hbad⟩ := hSharp
  exact ⟨sharp, a, ha, I a, fun y => by simp [I], hprof, hbad⟩

end N5Reduction
