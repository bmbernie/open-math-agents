import IndependentCoreRows
import IndependentCoreSlope
import LargeIndependentSetCut

/-! Average the core neighborhood cuts of a graph with twelve independent vertices. -/

namespace N5Reduction

open Finset SimpleGraph
open scoped Classical

noncomputable def neighborhoodColor (G : SimpleGraph V) (r : V) : Col :=
  fun x => if G.Adj r x then 0 else 1

noncomputable def coreNeighborhoodPenalty (G : SimpleGraph V) (T : Finset V) (x : V) : ℕ :=
  ∑ r ∈ T, min (((coreProfile G T x).filter (G.Adj r)).card)
    (((coreProfile G T x).filter (fun y => ¬ G.Adj r y)).card)

theorem coreNeighborhoodPenalty_lower (G : SimpleGraph V) (S : Finset V) (size : S.card = 12)
    (ht : G.CliqueFree 3) (independent : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (bad : ∀ c, 52 ≤ loss G c univ) :
    let T := Sᶜ
    let B := G.induce (T : Set V)
    338 + (∑ x, B.degree x ^ 2) ≤ 13 * B.edgeFinset.card + ∑ x ∈ S, coreNeighborhoodPenalty G T x := by
  let T := Sᶜ
  let B := G.induce (T : Set V)
  let C (r : V) := neighborhoodColor G r
  have thirteen : T.card = 13 := by
    rw [show T = Sᶜ from rfl, card_compl, size]
    decide
  have order : Fintype.card ↑(↑T : Set V) = 13 := by simp [thirteen]
  have htB : B.CliqueFree 3 := ht.comap (Embedding.induce _).isContained
  have hcolor {r x y : V} : C r x = C r y ↔ (G.Adj r x ↔ G.Adj r y) := by
    by_cases hx : G.Adj r x <;> by_cases hy : G.Adj r y <;> simp [C, neighborhoodColor, hx, hy]
  have coreSum : (∑ r ∈ T, loss G (C r) T) + 2 * (∑ x, B.degree x ^ 2) =
      13 * (2 * B.edgeFinset.card) := by
    have inner := Erdos23Catalogue.sum_neighborhood_cut_loss B htB
    rw [order] at inner
    have eq : (∑ r ∈ T, loss G (C r) T) =
        ∑ r : ↑(↑T : Set V), ∑ x : ↑(↑T : Set V), ∑ y : ↑(↑T : Set V),
          if B.Adj x y ∧ (B.Adj r x ↔ B.Adj r y) then (1 : ℕ) else 0 := by
      have reindex (f : V → ℕ) : (∑ x : ↑(↑T : Set V), f x) = ∑ x ∈ T, f x :=
        (sum_subtype T (p := fun x => x ∈ (T : Set V)) (fun _ => Iff.rfl) f).symm
      simp only [loss, total, mono, w, hcolor, B, induce_adj, ← ite_and, and_comm]
      let term (r x y : V) := if (G.Adj r x ↔ G.Adj r y) ∧ G.Adj x y then (1 : ℕ) else 0
      change (∑ r ∈ T, ∑ x ∈ T, ∑ y ∈ T, term r x y) =
        ∑ r : ↑(↑T : Set V), ∑ x : ↑(↑T : Set V), ∑ y : ↑(↑T : Set V), term r x y
      calc
        _ = ∑ r : ↑(↑T : Set V), ∑ x ∈ T, ∑ y ∈ T, term r x y := (reindex _).symm
        _ = _ := by
          apply sum_congr rfl
          intro r _
          calc
            _ = ∑ x : ↑(↑T : Set V), ∑ y ∈ T, term r x y := (reindex _).symm
            _ = _ := sum_congr rfl fun x _ => (reindex _).symm
    exact (congrArg (fun amount => amount + 2 * ∑ x, B.degree x ^ 2) eq).trans inner
  have each (r : V) : 52 ≤ loss G (C r) T + 2 * ∑ x ∈ S, min
      (((coreProfile G T x).filter (G.Adj r)).card)
      (((coreProfile G T x).filter (fun y => ¬ G.Adj r y)).card) := by
    have h := coreProfile_loss G S independent bad (C r)
    have zero (y : V) : C r y = 0 ↔ G.Adj r y := by
      by_cases hr : G.Adj r y <;> simp [C, neighborhoodColor, hr]
    have one (y : V) : C r y = 1 ↔ ¬ G.Adj r y := by
      by_cases hr : G.Adj r y <;> simp [C, neighborhoodColor, hr]
    simpa only [T, zero, one] using h
  have totalBound := sum_le_sum (s := T) (fun r _ => each r)
  simp only [sum_const, nsmul_eq_mul, thirteen, sum_add_distrib, ← mul_sum] at totalBound
  rw [sum_comm (s := T) (t := S)] at totalBound
  change 13 * 52 ≤ (∑ r ∈ T, loss G (C r) T) +
    2 * ∑ x ∈ S, coreNeighborhoodPenalty G T x at totalBound
  change 338 + (∑ x, B.degree x ^ 2) ≤ 13 * B.edgeFinset.card + ∑ x ∈ S, coreNeighborhoodPenalty G T x
  omega

namespace IndependentCoreSlope

/-- A family of twelve profiles that meets the cut lower bound must have a sharp
core and contain one of the indicated profiles. -/
theorem sharp_of_profiles {ι : Type*} (S : Finset ι) (size : S.card = 12) {e D : ℕ}
    (he : 26 ≤ e) (he' : e ≤ 42) (hD : minimumSquares 13 (2 * e) ≤ D) (even : D % 2 = 0)
    (profileSize incidence penalty : ι → ℕ)
    (capacity : ∑ i ∈ S, profileSize i ≤ 117 - 2 * e)
    (lower : 338 + D ≤ 13 * e + ∑ i ∈ S, penalty i)
    (allowed : ∀ i ∈ S, profileAllowed e D (profileSize i) (incidence i))
    (upper : ∀ i ∈ S, penalty i ≤ profilePenalty (profileSize i) (incidence i)) :
    sharpCore e D ∧ ∃ i ∈ S, candidateProfile e (profileSize i) (incidence i) ∧
      ¬ slopeInequality e D 3 2 (profileSize i) (penalty i) := by
  have weaken (p q : ℕ) {i : ι} (hi : i ∈ S)
      (h : slopeInequality e D p q (profileSize i) (profilePenalty (profileSize i) (incidence i))) :
      slopeInequality e D p q (profileSize i) (penalty i) :=
    (Nat.add_le_add_right (Nat.add_le_add_right (Nat.mul_le_mul_left (12 * q) (upper i hi)) _) _).trans_lt h
  have sharp : sharpCore e D := by
    rcases slope_or_sharp e D he he' hD even with sharp | ⟨p, q, _, hs⟩
    · exact sharp
    · have h := slope_sum S size e D p q profileSize penalty capacity
        (fun i hi => weaken p q hi (hs _ _ (allowed i hi)))
      omega
  have witness : ∃ i ∈ S, ¬ slopeInequality e D 3 2 (profileSize i) (penalty i) := by
    by_contra! hall
    have h := slope_sum S size e D 3 2 profileSize penalty capacity hall
    omega
  obtain ⟨i, hi, failed⟩ := witness
  exact ⟨sharp, i, hi, sharp_profile_candidates sharp (allowed i hi) (fun h => failed (weaken 3 2 hi h)), failed⟩

end IndependentCoreSlope

end N5Reduction
