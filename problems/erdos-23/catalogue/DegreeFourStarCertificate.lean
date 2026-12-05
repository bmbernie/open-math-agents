import DegreeFourStarGramExec

/-! Prepare the row types shared by the density-95 star certificates. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Finset

structure StarInterval where
  lower : ℕ
  upper : ℕ
  profileCount : ℕ → Option ℕ := fun _ => none

structure StarFacts (interval : StarInterval) (A : AdjMatrix 25) (v : Fin 25) : Prop where
  bad : CutObstruction 25 95 95 A
  pivot : degree A v = 4
  cap : ∀ x, degree A x ≤ 9
  minimum : ∀ x, 4 ≤ degree A x
  saturated : ∀ x y, x ≠ y → A x y = false → ∃ z, A x z = true ∧ A y z = true
  lower : interval.lower ≤ starDegreeMass A v
  upper : starDegreeMass A v ≤ interval.upper
  counts : ∀ s c, interval.profileCount s = some c → starProfileCount A v s = c

def StarInterval.sampleAllowed (interval : StarInterval) {h : ℕ} (B : AdjMatrix (h + 1)) : Prop :=
  starExcess B 0 ≤ interval.upper - 24 ∧ ComplementaryProfilesAdjacent B 0 ∧
    ∀ i : Fin 5, (interval.profileCount i.val).isSome = true →
      starProfileCount B 0 i.val ≤ (interval.profileCount i.val).getD 0

instance (interval : StarInterval) {h : ℕ} (B : AdjMatrix (h + 1)) :
    Decidable (interval.sampleAllowed B) := by
  unfold StarInterval.sampleAllowed
  infer_instance

theorem StarInterval.sampleAllowed_relabel (interval : StarInterval) {h : ℕ}
    (B : AdjMatrix (h + 1)) (p : Fin (h + 1) ≃ Fin (h + 1)) (hp : p 0 = 0) :
    interval.sampleAllowed B → interval.sampleAllowed (relabel B p) := by
  intro ⟨excess, adjacent, counts⟩
  refine ⟨?_, ComplementaryProfilesAdjacent.relabel p 0 (hp.symm ▸ adjacent), ?_⟩
  · simpa only [starExcess_relabel, hp] using excess
  · simpa only [starProfileCount_relabel, hp] using counts

theorem StarFacts.sampleAllowed {interval : StarInterval} {A : AdjMatrix 25} {v : Fin 25}
    (facts : StarFacts interval A v) {h : ℕ} (e : Fin (h + 1) ↪ Fin 25)
    (ev : e 0 = v) (four : degree (sample A e) 0 = 4) :
    interval.sampleAllowed (sample A e) := by
  have eligible : Eligible A v := ⟨facts.pivot, fun x hn ad => facts.saturated v x hn.symm ad⟩
  have same : degree (sample A e) 0 = degree A (e 0) := by rw [ev, four, facts.pivot]
  have mass := starDegreeMass_eq facts.bad.symmetric facts.bad.loopless facts.bad.triangleFree eligible
  have ambient := complementaryProfilesAdjacent_of_saturated A v facts.bad.symmetric
    facts.bad.triangleFree facts.saturated
  refine ⟨?_, ComplementaryProfilesAdjacent.sample e 0 same (ev.symm ▸ ambient), ?_⟩
  · have bound := starExcess_sample_le A e 0 same
    rw [ev] at bound
    have upper := facts.upper
    omega
  · intro i hi
    obtain ⟨c, hc⟩ := Option.isSome_iff_exists.mp hi
    have bound := starProfileCount_sample_le A e 0 i.val same
    rw [ev, facts.counts i.val c hc] at bound
    simpa [hc] using bound

namespace StarFacts

private theorem symmLoop {interval : StarInterval} {A : AdjMatrix 25} {v : Fin 25}
    (facts : StarFacts interval A v) : Symmetric A ∧ Loopless A :=
  ⟨facts.bad.symmetric, facts.bad.loopless⟩

def prepareCut {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : PinnedWeightedRows.Label (k + 1) → Option Bool) : PreparedRow 25 h (StarFacts interval) :=
  let row := ofCut fit word hd paint (fun _ _ (h : StarFacts interval _ _) => h.bad)
  prepareWeighted row rfl word 104 (colorCoeff paint) (fun _ => rfl)

def prepareMatching {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : PinnedWeightedRows.Label (k + 1) → Option Bool)
    (i j : Fin (k + 1)) (ne : i ≠ j) (edge : matrix (k + 1) word i j = true)
    (free_i : paint (.inl i) = none) (free_j : paint (.inl j) = none) :
    PreparedRow 25 h (StarFacts interval) :=
  let row := ofMatchingEdge fit word hd paint i j ne edge free_i free_j (fun _ _ (h : StarFacts interval _ _) => h.bad)
  prepareWeighted row rfl word 106 (colorCoeff paint) (fun _ => rfl)

def prepareDensity {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (upper : Bool) : PreparedRow 25 h (StarFacts interval) :=
  let row := ofDensity fit word hd upper (fun _ _ (h : StarFacts interval _ _) => h.bad)
  prepareWeighted row rfl word (if upper then -190 else 190) (fun _ _ => if upper then -1 else 1)
    (fun _ => rfl)

def prepareCross {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (upper : Bool) (m : ℕ)
    (valid : if upper then interval.upper ≤ 4 + m else 4 + m ≤ interval.lower) :
    PreparedRow 25 h (StarFacts interval) :=
  let sign : ℤ := if upper then -1 else 1
  let limit : ℤ := sign * (4 + m : ℕ)
  let row := ofCross fit word hd sign limit
    (fun _ _ (facts : StarFacts interval _ _) => ⟨facts.bad.symmetric, facts.bad.loopless, facts.pivot⟩)
    (fun _ _ facts => by
      cases upper <;> dsimp [sign, limit] at valid ⊢
      · have h := valid.trans facts.lower
        omega
      · have h := facts.upper.trans valid
        omega)
  prepareWeighted row rfl word (2 * limit) (endpointCoeff (starCoeff word sign)) (fun _ => rfl)

def prepareRootDegree {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (i : Fin (k + 1)) (upper : Bool) : PreparedRow 25 h (StarFacts interval) :=
  let sign : ℤ := if upper then -1 else 1
  let limit : ℤ := if upper then -9 else 4
  let row := ofRootDegree fit word hd i sign limit (fun _ _ (facts : StarFacts interval _ _) => facts.symmLoop)
    (fun _ _ facts x => by
      cases upper <;> dsimp [sign, limit]
      · have h := facts.minimum x; omega
      · have h := facts.cap x; omega)
  prepareWeighted row rfl word (2 * limit) (endpointCoeff (degreeCoeff i sign)) (fun _ => rfl)

def prepareShape {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ 25) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (size count : ℕ) (sign : ℤ) (specified : interval.profileCount size = some count) :
    PreparedRow 25 h (StarFacts interval) :=
  let row := ofShape fit room word hd size sign (sign * count)
    (fun _ _ (facts : StarFacts interval _ _) => ⟨facts.bad.symmetric, facts.pivot⟩)
    (fun _ _ facts => by rw [facts.counts size count specified])
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofShape, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

def prepareFreeMass {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : PinnedWeightedRows.Label (k + 1) → Option Bool) : PreparedRow 25 h (StarFacts interval) :=
  let row := ofFreeMass fit word hd paint (fun _ _ (facts : StarFacts interval _ _) => facts.bad)
    (fun _ _ facts => facts.cap)
  prepareWeighted row rfl word 1768 (freeMassCoeff paint) (fun _ => rfl)

def prepareRootBias {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ 25) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (paint : PinnedWeightedRows.Label (k + 1) → Option Bool)
    (fixedOutside : ∀ p, (paint (.inr p)).isSome = true)
    (independent : ∀ i j, paint (.inl i) = none → paint (.inl j) = none →
      matrix (k + 1) word i j = false) : PreparedRow 25 h (StarFacts interval) :=
  let row := ofRootBias fit room word hd paint fixedOutside independent
    (fun _ _ (facts : StarFacts interval _ _) => facts.bad) (fun _ _ facts => facts.cap)
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofRootBias, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

def prepareOutsideDegree {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ 25) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (target : ℕ) : PreparedRow 25 h (StarFacts interval) :=
  let row := ofOuterDegree fit room word hd (fun i => target.testBit i.val) 9 (-1)
    (fun _ _ (facts : StarFacts interval _ _) => facts.symmLoop)
    (fun _ _ facts x => by have bound := facts.cap x; omega)
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofOuterDegree, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

def prepareOutsideSaturation {interval : StarInterval} {h k : ℕ}
    (fit : k + 2 ≤ h) (room : h + 1 ≤ 25) (word : ℕ) (hd : degree (matrix (k + 1) word) 0 = 4)
    (i : Fin (k + 1)) (target : ℕ) (absent : target.testBit i.val = false)
    (noCommon : ∀ j, target.testBit j.val = true → matrix (k + 1) word i j = false) :
    PreparedRow 25 h (StarFacts interval) :=
  let row := ofOuterSaturation fit room word hd i (fun j => target.testBit j.val) absent noCommon
    (fun _ _ (facts : StarFacts interval _ _) => facts.symmLoop)
    (fun _ _ facts => facts.saturated)
  prepareTwo row rfl word _ (fun _ => rfl) (by
    intro B hm
    simp [row, ofOuterSaturation, ofLocal, Erdos23Catalogue.PinnedLocalSampling.raw, hm])

end StarFacts

theorem impossible_of_scores {interval : StarInterval} {A : AdjMatrix 25} {v : Fin 25}
    (facts : StarFacts interval A v) {h : ℕ} (room : 5 ≤ h + 1) (fit : h + 1 ≤ 25)
    {words : List ℕ} (cover : CoversEligible (h + 1) (by omega) words)
    (groups : List (CheckedGroup 25 h (StarFacts interval)))
    (checked : ∀ word ∈ words, interval.sampleAllowed (matrix (h + 1) word) →
      evalCheckedGroups groups (matrix (h + 1) word) < 0) : False := by
  have eligible : Eligible A v := ⟨facts.pivot, fun x hn ad => facts.saturated v x hn.symm ad⟩
  let rows := groups.flatMap (·.rows)
  let source := rows.map fun (w, row) => (w, row.source)
  apply contradiction v facts.bad.symmetric facts.bad.loopless facts.bad.triangleFree eligible
    room fit cover interval.sampleAllowed (score := scoreRows source)
  · exact interval.sampleAllowed_relabel
  · exact facts.sampleAllowed
  · exact fun B p hp => pinnedAverage_relabel _ B p hp
  · exact scoreRows_supported source
  · intro word hw shape
    rw [← evalPreparedRows_eq rows]
    change evalPreparedRows (groups.flatMap (·.rows)) (matrix (h + 1) word) < 0
    rw [← evalCheckedGroups_eq groups]
    exact checked word hw shape
  · exact scoreRows_nonnegative source A v facts

end Erdos23Catalogue.DegreeFourStarCoverage
