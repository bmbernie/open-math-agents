import IndependentCoreSlopeCheck
import IndependentCoreMaskBridge
import IndependentCoreNeighborhoodCuts
import IndependentCoreUpper

/-! Interpret a checked core slope as a bound on the actual neighborhood cuts. -/

namespace N5Reduction.IndependentCoreSlope

open Finset Erdos23Enumeration IndependentCoreMask
open scoped Classical

private theorem maskPenalty_labels {word : ℕ} {T I : Finset V} (G : SimpleGraph V)
    (label : Fin 13 ≃ ↥T) (inside : I ⊆ T) (adjacency : ∀ i j : Fin 13,
      decide (G.Adj (label i) (label j)) = matrix 13 word i j) :
    maskPenalty (rowMasks word) (maskOf label I) =
      ∑ r ∈ T, min ((I.filter (G.Adj r)).card) ((I.filter (fun x => ¬ G.Adj r x)).card) := by
  have edge (r i : Fin 13) : adj word r.val i.val = decide (G.Adj (label r) (label i)) :=
    (adjacency r i).symm
  have count (r : Fin 13) : (∑ i : Fin 13, if (maskOf label I).testBit i.val &&
      adj word r.val i.val then (1 : ℕ) else 0) = (I.filter (G.Adj (label r))).card := by
    simp only [maskOf_bit, edge, Bool.and_eq_true, decide_eq_true_eq]
    rw [sum_labels label (fun x => if x ∈ I ∧ G.Adj (label r) x then 1 else 0), ← card_filter]
    congr 1
    ext x
    simp only [mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨inside h.1, h⟩⟩
  rw [maskPenalty_eq, ← sum_labels label]
  apply sum_congr rfl
  intro r _
  rw [count, ones_maskOf label inside]
  have part := card_filter_add_card_filter_not (G.Adj (label r)) (s := I)
  congr 1
  omega

/-- The checked slope eliminates a cut obstruction with the given core word. -/
theorem slope_eliminates {word p q : ℕ} {neighbors : List ℕ} (G : SimpleGraph V) (S : Finset V)
    (size : S.card = 12) (label : Fin 13 ≃ ↥(Sᶜ : Finset V)) (adjacency : ∀ i j : Fin 13,
      decide (G.Adj (label i) (label j)) = matrix 13 word i j)
    (ht : G.CliqueFree 3) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (cap : ∀ x, G.degree x ≤ 9) (minimum : ∀ x ∈ S, 4 ≤ G.degree x)
    (bad : ∀ c, 52 ≤ loss G c univ) (checked : verifiesSlope word p q neighbors = true) : False := by
  let T := Sᶜ
  let U := ↑(↑T : Set V)
  let B := G.induce (T : Set V)
  let e := B.edgeFinset.card
  let D := ∑ x, B.degree x ^ 2
  let profile (a : V) := coreProfile G T a
  have thirteen : T.card = 13 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have reindex (f : V → ℕ) : (∑ x : U, f x) = ∑ x ∈ T, f x :=
    (sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl) f).symm
  have degreeCore (y : U) : B.degree y = ∑ z ∈ T, w G y z := by
    rw [← B.card_neighborFinset_eq_degree, B.neighborFinset_eq_filter, card_filter]
    exact reindex (w G y)
  have coreTotal : total (w G) T = 2 * e := by
    rw [show 2 * e = ∑ x, B.degree x from B.sum_degrees_eq_twice_card_edges.symm]
    simp only [degreeCore]
    exact (reindex fun y => ∑ z ∈ T, w G y z).symm
  have he : Erdos23Profile.maskEdges 13 word = e := by
    rw [Erdos23Profile.maskEdges, orderedEdges_labels G label adjacency, coreTotal]
    omega
  have hD : (∑ v : Fin 13, (degree (matrix 13 word) v)^2) = D := by
    simp only [degree_labels G label adjacency, D, degreeCore]
    exact (sum_labels label (fun x => (∑ y ∈ T, w G x y)^2)).trans
      ((reindex fun x => (∑ y ∈ T, w G x y)^2).symm)
  have capacity : ∑ a ∈ S, (profile a).card ≤ 117 - 2 * e := by
    have h := independentCore_capacity G S 9 cap
    change (∑ a ∈ S, (profile a).card) + total (w G) T ≤ T.card * 9 at h
    rw [coreTotal, thirteen] at h
    omega
  have lower := coreNeighborhoodPenalty_lower G S size ht independent bad
  change 338 + D ≤ 13 * e + ∑ a ∈ S, coreNeighborhoodPenalty G T a at lower
  have upper := slope_sum S size e D p q (fun a => (profile a).card) (coreNeighborhoodPenalty G T) capacity
    fun a ha => by
      have inside : profile a ⊆ T := filter_subset _ _
      let mask := maskOf label (profile a)
      have fit : mask < 2 ^ 13 := encodeMask_lt _ _
      have ind : Erdos23Profile.independentMask 13 word mask := by
        intro i j hi hj
        simp only [mask, maskOf_bit, decide_eq_true_eq] at hi hj
        change matrix 13 word i j = false
        rw [← adjacency]
        exact decide_eq_false (coreProfile_independent G ht T a _ hi _ hj)
      have hsize : Erdos23Profile.ones 13 mask = (profile a).card := ones_maskOf label inside
      have hcard : (profile a).card = G.degree a := card_coreProfile_compl G S independent ha
      have hmin : 4 ≤ Erdos23Profile.ones 13 mask := by rw [hsize, hcard]; exact minimum a ha
      have hmax : Erdos23Profile.ones 13 mask ≤ 9 := by rw [hsize, hcard]; exact cap a
      have h := slope_of_verifiesSlope checked fit ind hmin hmax
      rw [he, hD, hsize, maskPenalty_labels G label inside adjacency] at h
      exact h
  exact (not_lt_of_ge lower) upper

end N5Reduction.IndependentCoreSlope
