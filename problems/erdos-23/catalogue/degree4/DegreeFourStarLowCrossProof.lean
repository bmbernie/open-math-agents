import DegreeFourStarHostCoverage
import DegreeFourStarLowCrossVerifier

namespace DegreeFourStarLowCross
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage Finset
/-- At density 95, an eligible degree-four star cannot have at most 22 edges
to its twenty nonneighbors in a cut obstruction. -/
theorem lowCrossImpossible_of_scores
    (checked : ∀ word ∈ degreeFourStars9.maskArray.toList,
      starExcess (matrix 9 word) 0 ≤ 2 → score word < 0)
    {A : AdjMatrix 25} (v : Fin 25) (bad : CutObstruction 25 95 95 A)
    (pivot : degree A v = 4) (cap : ∀ x, degree A x ≤ 9)
    (saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true)
    (mass : starDegreeMass A v ≤ 26) : False := by
  have ha : Eligible A v := ⟨pivot, fun x hn edge => saturated v x hn.symm edge⟩
  have hs : starExcess A v ≤ 2 := by
    have eq := starDegreeMass_eq bad.symmetric bad.loopless bad.triangleFree ha
    omega
  let facts : Facts A v := ⟨bad, pivot, cap, saturated, mass, hs⟩
  let source := rows.map fun (w, row) => (w, row.source)
  apply contradiction v bad.symmetric bad.loopless bad.triangleFree ha (by decide) (by decide)
    coveredDegreeFourStars9 (fun B => starExcess B 0 ≤ 2) (score := scoreRows source)
  · intro B p hp hb
    rw [starExcess_relabel, hp]
    exact hb
  · intro e he hdegree
    have q : degree (sample A e) 0 = degree A (e 0) := by rw [he, hdegree, pivot]
    have hh := starExcess_sample_le A e 0 q
    rw [he] at hh
    exact hh.trans hs
  · exact fun B p hp => pinnedAverage_relabel _ B p hp
  · exact scoreRows_supported source
  · intro word hw hwshape
    rw [← evalPreparedRows_eq rows]
    change evalPreparedRows (groups.flatMap (·.rows)) (matrix 9 word) < 0
    rw [← evalPreparedGroups_eq groups]
    exact checked word hw hwshape
  · exact scoreRows_nonnegative source A v facts

#print axioms lowCrossImpossible_of_scores

end DegreeFourStarLowCross
