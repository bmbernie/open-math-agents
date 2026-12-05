import DegreeFourStarPureDoubleData

namespace DegreeFourStarPureDouble
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage Finset

/-- The local profile restriction inherited by the ten-vertex samples. -/
def HostShape (B : AdjMatrix 10) : Prop :=
  starProfileCount B 0 2 ≤ 5 ∧ starProfileCount B 0 3 = 0 ∧ starProfileCount B 0 4 = 0

instance (B : AdjMatrix 10) : Decidable (HostShape B) := by
  unfold HostShape
  infer_instance

/-- Reduce the pure-double case to the covered sample types and their
strictly negative finite scores. -/
theorem pureDoubleImpossible_of_scores
    (cover : CoversEligible 10 (by decide) degreeFourStars10.maskArray.toList)
    (checked : ∀ word ∈ degreeFourStars10.maskArray.toList, HostShape (matrix 10 word) → score word < 0)
    {A : AdjMatrix 25} {v : Fin 25} (facts : Facts A v) : False := by
  have ha : Eligible A v :=
    ⟨facts.pivot, fun x hn edge => facts.saturated v x hn.symm edge⟩
  let source := rows.map fun (w, row) => (w, row.source)
  apply contradiction v facts.bad.symmetric facts.bad.loopless facts.bad.triangleFree ha
    (by decide) (by decide) cover HostShape (score := scoreRows source)
  · intro B p hp hb
    unfold HostShape at hb ⊢
    simp only [starProfileCount_relabel, hp]
    exact hb
  · intro e ev hd
    have same : degree (sample A e) 0 = degree A (e 0) := by rw [ev, hd, facts.pivot]
    have two := starProfileCount_sample_le A e 0 2 same
    have three := starProfileCount_sample_le A e 0 3 same
    have four := starProfileCount_sample_le A e 0 4 same
    rw [ev, facts.countTwo] at two
    rw [ev, facts.countThree] at three
    rw [ev, facts.countFour] at four
    exact ⟨two, Nat.eq_zero_of_le_zero three, Nat.eq_zero_of_le_zero four⟩
  · exact fun B p hp => pinnedAverage_relabel _ B p hp
  · exact scoreRows_supported source
  · intro word hw hs
    rw [← evalPreparedRows_eq rows]
    change evalPreparedRows (groups.flatMap (·.rows)) (matrix 10 word) < 0
    rw [← evalPreparedGroups_eq groups]
    exact checked word hw hs
  · exact scoreRows_nonnegative source A v facts

#print axioms pureDoubleImpossible_of_scores

end DegreeFourStarPureDouble
