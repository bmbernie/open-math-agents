import IndependentCoreSeedCoverage

/-! Replay the small census selected by the tight degree constraints. -/

namespace Erdos23Enumeration.IndependentCoreLayout

def tightSeeds (e : ℕ) (words : List ℕ) : List SharpTailSeed :=
  words.filterMap fun word =>
    let K := e - countEdges 9 word
    if (K = 16 ∨ (e = 27 ∧ K = 17)) ∧ (∀ i : Fin 9, 2 ≤ degree (matrix 9 word) i)
    then some ⟨e,word,K⟩ else none

theorem tightSeeds_append (e : ℕ) (xs ys : List ℕ) :
    tightSeeds e (xs ++ ys) = tightSeeds e xs ++ tightSeeds e ys := by
  simp only [tightSeeds, List.filterMap_append]

theorem tightSeeds_drop_split (e : ℕ) (words : List ℕ) (first count : ℕ) :
    tightSeeds e (words.drop first) =
      tightSeeds e ((words.drop first).take count) ++ tightSeeds e (words.drop (first + count)) := by
  rw [← List.drop_drop, ← tightSeeds_append, List.take_append_drop]

theorem seed_mem_tightSeeds {e word : ℕ} {words : List ℕ} (hw : word ∈ words)
    (small : let K := e - orderedEdges (matrix 9 word) / 2
      K = 16 ∨ (e = 27 ∧ K = 17))
    (degrees : ∀ i : Fin 9, 2 ≤ degree (matrix 9 word) i) :
    ⟨e, word, e - orderedEdges (matrix 9 word) / 2⟩ ∈ tightSeeds e words := by
  dsimp only at small
  have hc : orderedEdges (matrix 9 word) / 2 = countEdges 9 word := by
    rw [← countEdges_eq]
    omega
  rw [hc] at small ⊢
  exact List.mem_filterMap.mpr ⟨word, hw, by simp [small,degrees]⟩

def verifyTightSeed (seed : SharpTailSeed) (moves : List LeafMove) (targets : GraphWordTable) :
    Bool :=
  (tightAssignments (matrix 9 seed.tailWord) seed.coreEdges seed.crossEdges).all
      (fun profiles => verifyLeaf 4 9 seed.tailWord profiles moves targets)

def TightSeedCovered (targets : GraphWordTable) (seed : SharpTailSeed) : Prop :=
  ∀ profiles ∈ tightAssignments (matrix 9 seed.tailWord) seed.coreEdges seed.crossEdges,
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord 4 9 seed.tailWord profiles)) order = matrix 13 target

theorem tightSeedCovered_of_checked {seed : SharpTailSeed} {moves : List LeafMove}
    {targets : GraphWordTable} (checked : verifyTightSeed seed moves targets = true) :
    TightSeedCovered targets seed := by
  intro profiles found
  exact verifiedLeaf_relabel (List.all_eq_true.mp checked _ found)

theorem tightSeedsCovered_nil (targets : GraphWordTable) :
    ∀ seed ∈ ([] : List SharpTailSeed), TightSeedCovered targets seed := by
  intro seed impossible
  cases impossible

theorem tightSeedsCovered_cons {targets : GraphWordTable} {seed : SharpTailSeed}
    {seeds : List SharpTailSeed} (head : TightSeedCovered targets seed)
    (tail : ∀ seed ∈ seeds, TightSeedCovered targets seed) :
    ∀ entry ∈ seed :: seeds, TightSeedCovered targets entry := by
  intro entry present
  rcases List.mem_cons.mp present with rfl | occurs
  · exact head
  · exact tail entry occurs

theorem tightSeedsCovered_append {targets : GraphWordTable} {xs ys : List SharpTailSeed}
    (left : ∀ seed ∈ xs, TightSeedCovered targets seed)
    (right : ∀ seed ∈ ys, TightSeedCovered targets seed) :
    ∀ seed ∈ xs ++ ys, TightSeedCovered targets seed := fun seed mem =>
  (List.mem_append.mp mem).elim (left seed) (right seed)

end Erdos23Enumeration.IndependentCoreLayout
