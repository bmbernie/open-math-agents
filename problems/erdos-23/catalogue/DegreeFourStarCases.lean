import DegreeFourStarReplay

/-! Exhaust the profile counts of a degree-four star at density 95. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Finset

theorem starDegreeMass_bounds {A : AdjMatrix 25} {v : Fin 25}
    (symmetric : Symmetric A) (loopless : Loopless A) (triangleFree : TriangleFree A)
    (eligible : Eligible A v) (cap : ∀ x, degree A x ≤ 9) :
    24 ≤ starDegreeMass A v ∧ starDegreeMass A v ≤ 36 := by
  have mass := starDegreeMass_eq symmetric loopless triangleFree eligible
  refine ⟨by omega, ?_⟩
  let S := univ.filter fun x => A v x = true
  have cardS : S.card = 4 := by
    rw [← eligible.1, degree, card_eq_sum_ones, show S = univ.filter
      (fun x => A v x = true) from rfl, sum_filter]
  calc
    starDegreeMass A v ≤ ∑ x ∈ S, (9 : ℕ) := sum_le_sum fun x _ => cap x
    _ = 36 := by simp [cardS]

/-- The five possible profile multiplicities when there are 25 edges from the
four neighbors of the center to the twenty outside vertices. -/
theorem fiveExcessCases {A : AdjMatrix 25} {v : Fin 25} (eligible : Eligible A v)
    (excess : starExcess A v = 5) :
    let doubles := starProfileCount A v 2
    let triples := starProfileCount A v 3
    let quadruples := starProfileCount A v 4
    (doubles = 0 ∧ triples = 1 ∧ quadruples = 1) ∨
    (doubles = 2 ∧ triples = 0 ∧ quadruples = 1) ∨
    (doubles = 1 ∧ triples = 2 ∧ quadruples = 0) ∨
    (doubles = 3 ∧ triples = 1 ∧ quadruples = 0) ∨
    (doubles = 5 ∧ triples = 0 ∧ quadruples = 0) := by
  have eq := (starExcess_eq_counts eligible).symm.trans excess
  dsimp only
  omega

/-- A reusable partition of the degree-four case by the number of incidences
from the center's four neighbors to its twenty nonneighbors. -/
theorem impossible_of_star_cases {A : AdjMatrix 25} {v : Fin 25}
    (bad : CutObstruction 25 95 95 A) (eligible : Eligible A v)
    (cap : ∀ x, degree A x ≤ 9)
    (low : starDegreeMass A v ≤ 26 → False)
    (middle : 27 ≤ starDegreeMass A v → starDegreeMass A v ≤ 28 → False)
    (five : starExcess A v = 5 → False)
    (six : starDegreeMass A v = 30 → False)
    (seven : starDegreeMass A v = 31 → False)
    (high : 32 ≤ starDegreeMass A v → starDegreeMass A v ≤ 36 → False) : False := by
  have bounds := starDegreeMass_bounds bad.symmetric bad.loopless bad.triangleFree eligible cap
  have mass := starDegreeMass_eq bad.symmetric bad.loopless bad.triangleFree eligible
  by_cases hlow : starDegreeMass A v ≤ 26
  · exact low hlow
  by_cases hmiddle : starDegreeMass A v ≤ 28
  · exact middle (by omega) hmiddle
  by_cases hfive : starDegreeMass A v = 29
  · exact five (by omega)
  by_cases hsix : starDegreeMass A v = 30
  · exact six hsix
  by_cases hseven : starDegreeMass A v = 31
  · exact seven hseven
  exact high (by omega) bounds.2

end Erdos23Catalogue.DegreeFourStarCoverage
