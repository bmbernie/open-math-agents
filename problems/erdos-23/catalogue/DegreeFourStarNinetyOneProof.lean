import DegreeFourStarNinetyOneContext
import DegreeFourStarHostCoverage

namespace DegreeFourStarNinetyOne

open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

theorem impossible_of_scores {A : AdjMatrix 25} {v : Fin 25} (facts : Facts A v)
    (rows : List (ℕ × PreparedRow 25 8 Facts))
    (checked : ∀ word ∈ degreeFourStars9.maskArray.toList,
      ComplementaryProfilesAdjacent (matrix 9 word) 0 → evalPreparedRows rows (matrix 9 word) < 0) : False := by
  let source := rows.map fun (w, row) => (w, row.source)
  have eligible : Eligible A v := ⟨facts.pivot, fun x hn edge => facts.saturated v x hn.symm edge⟩
  apply contradiction v facts.bad.symmetric facts.bad.loopless facts.bad.triangleFree eligible
    (by decide) (by decide) coveredDegreeFourStars9 (fun B => ComplementaryProfilesAdjacent B 0)
    (score := scoreRows source)
  · intro B p hp h
    exact ComplementaryProfilesAdjacent.relabel p 0 (hp.symm ▸ h)
  · intro e ev hd
    have same : degree (sample A e) 0 = degree A (e 0) := by rw [ev, hd, facts.pivot]
    have ambient := complementaryProfilesAdjacent_of_saturated A v facts.bad.symmetric
      facts.bad.triangleFree facts.saturated
    exact ComplementaryProfilesAdjacent.sample e 0 same (ev.symm ▸ ambient)
  · exact fun B p hp => pinnedAverage_relabel _ B p hp
  · exact scoreRows_supported source
  · intro word hw hs
    rw [← evalPreparedRows_eq rows]
    exact checked word hw hs
  · exact scoreRows_nonnegative source A v facts

end DegreeFourStarNinetyOne
