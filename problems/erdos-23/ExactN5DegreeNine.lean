import GraphReduction
open Finset Erdos23Enumeration Erdos23Finite N5Reduction
open Erdos23Catalogue.DegreeFourStarCoverage
open scoped Classical

theorem exactN5DegreeNine
    (residual : ∀ A : AdjMatrix 25, CutObstruction 25 89 102 A →
      orderedEdges A ≠ 180 →
      orderedEdges A ≠ 182 →
      (∀ i, degree A i ≤ 9) →
      (∀ i j, i ≠ j → A i j = false → ∃ k, A i k = true ∧ A j k = true) →
      (∀ i, 3 ≤ degree A i) → (∃ x, degree A x ≤ 8) →
      (orderedEdges A ≤ 200 → ∀ i, 4 ≤ degree A i) →
      (orderedEdges A ≤ 182 → ∀ i, 5 ≤ degree A i) →
      (∀ v, degree A v = 4 → 8 ≤ (univ.filter (fun x =>
        (univ.filter (fun y => A v y && A x y)).card = 1)).card) →
      (∀ v, degree A v = 5 →
        let neighbors := univ.filter (fun x => A v x = true)
        let singletons := (neighborsᶜ.erase v).filter (fun x =>
          (univ.filter (fun y => A v y && A x y)).card = 1)
        302 ≤ orderedEdges A / 2 + 4 * starDegreeMass A v +
          ∑ x ∈ singletons, (degree A x + 2)) →
      (orderedEdges A ≤ 200 → ∀ v, degree A v = 4 →
        120 ≤ orderedEdges A / 2 + ∑ x ∈ univ.filter (fun x => A v x = true), degree A x) →
      (orderedEdges A = 190 → ∀ v, degree A v = 4 →
        27 ≤ ∑ x ∈ univ.filter (fun x => A v x = true), degree A x) →
      (orderedEdges A = 190 → ∀ v, degree A v = 4 → starDegreeMass A v = 29 →
        ¬ (starProfileCount A v 2 = 0 ∧ starProfileCount A v 3 = 1 ∧ starProfileCount A v 4 = 1)) →
      (orderedEdges A = 184 → (∀ i, 7 ≤ degree A i) → ∀ i, degree A i ≤ 8) →
      (∀ S : Finset (Fin 25), (∀ i ∈ S, ∀ j ∈ S, A i j = false) →
        S.card ≤ 11 ∧ (202 ≤ orderedEdges A → S.card ≤ 10)) →
      (∀ S : Finset (Fin 25), S.card = 11 → (∀ i ∈ S, ∀ j ∈ S, A i j = false) →
        178 ≤ orderedEdges A → orderedEdges A ≤ 184 →
        let e := inducedOrderedEdges A Sᶜ / 2
        28 ≤ e ∧ e ≤ 32 ∧ (orderedEdges A = 178 → 29 ≤ e)) →
      HasHexagonWitnesses A → NoPentagonDeletionPair A → Erdos23Clebsch.NoDeletionPair A →
      Erdos23CirculantThirteen.NoDeletion A → Erdos23CirculantThirteen.NoAffordableDeletionPair A →
      (∀ k, orderedEdges A / 2 + 12 * k < 5 * 26 →
        Erdos23Template.NoMapAfter A cycleAdjacent k) →
      (∀ root : Fin 5 ↪ Fin 25,
        (∀ i j, A (root i) (root j) = true ↔ cycleAdjacent i j) →
        let short := univ.filter fun x => (univ.filter fun i => A (root i) x = true).card < 2
        5 * 26 ≤ orderedEdges A / 2 + 3 * ∑ v ∈ short, degree A v / 2) →
      (∀ k, 4 * (orderedEdges A / 2) + 44 * k < 19 * 26 →
        Erdos23Template.NoMapAfter A Erdos23CirculantNineteen.adjacent k) → False) :
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 25)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  exact N5Reduction.erdos23_n5_of_remaining_cases residual

#print axioms exactN5DegreeNine
#print axioms N5Reduction.degree_five_singleton_budget
#print axioms Erdos23SwitchSat.MinFive.minimum_five_maximum_eight_impossible_91
#print axioms DegreeFourStarNinetyOne.noObstruction
#print axioms Erdos23SwitchSat.maximum_eight_impossible_91
#print axioms Erdos23SwitchSat.Uniform.pivot_impossible_91
#print axioms N5Reduction.high_pivot_mass_91
#print axioms Erdos23Certificate90H8.eliminates
#print axioms N5Reduction.degree_nine_impossible_of_minimum_seven_92
#print axioms N5Reduction.cut_of_large_max_degree

#print axioms DegreeFourStarLowCross.lowCrossImpossible
#print axioms Erdos23Clebsch.cut
