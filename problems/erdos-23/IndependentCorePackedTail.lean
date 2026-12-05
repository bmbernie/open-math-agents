import IndependentCoreSeedCoverage

/-! Traverse a tail search using exact packed degrees and adjacency rows. -/

namespace Erdos23Enumeration.IndependentCoreLayout

structure PackedTail where
  degreeWord : ℕ
  neighborhoodWord : ℕ

def PackedTail.degree (packed : PackedTail) {t : ℕ} (i : Fin t) : ℕ :=
  (packed.degreeWord >>> (4 * i.val)) % 16

def PackedTail.matrix (packed : PackedTail) (t : ℕ) : AdjMatrix t :=
  fun i j => packed.neighborhoodWord.testBit (t * i.val + j.val)

abbrev PackedTail.Valid (packed : PackedTail) (t word : ℕ) : Prop :=
  (∀ i : Fin t, packed.degree i = Erdos23Enumeration.degree (Erdos23Enumeration.matrix t word) i) ∧
    (∀ i j : Fin t, packed.matrix t i j = Erdos23Enumeration.matrix t word i j)

def PackedTail.verify (packed : PackedTail) (t word : ℕ) : Bool :=
  decide (packed.Valid t word)

theorem PackedTail.Valid.matrix_eq {t word : ℕ} {packed : PackedTail}
    (valid : packed.Valid t word) : packed.matrix t = Erdos23Enumeration.matrix t word := by
  funext i j
  exact valid.2 i j

def verifySharpSlicePacked (h t tailWord e K remaining : ℕ) (current : List ℕ)
    (packed : PackedTail) (moves : List LeafMove) (targets : GraphWordTable) : Bool :=
  let tail := packed.matrix t
  (generateProfiles (tailChoicesDegrees h tail packed.degree)
    (keepCorePrefixDegrees h tail packed.degree e K) remaining current).all
    (fun profiles => verifyLeaf h t tailWord profiles moves targets)

theorem verifySharpSlicePacked_eq (h t tailWord e K remaining : ℕ) (current : List ℕ)
    (packed : PackedTail) (moves : List LeafMove) (targets : GraphWordTable)
    (valid : packed.Valid t tailWord) :
    verifySharpSlicePacked h t tailWord e K remaining current packed moves targets =
      verifySharpSlice h t tailWord e K remaining current moves targets := by
  unfold verifySharpSlicePacked verifySharpSlice
  dsimp only
  rw [valid.matrix_eq,
    show tailChoicesDegrees h (matrix t tailWord) packed.degree = tailChoices h (matrix t tailWord)
      from funext (tailChoicesDegrees_eq h _ _ valid.1),
    show keepCorePrefixDegrees h (matrix t tailWord) packed.degree e K =
      keepCorePrefix h (matrix t tailWord) e K
      from funext (keepCorePrefixDegrees_eq h _ _ valid.1 e K)]

theorem nodeCovered_of_packed_slice {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {remaining : ℕ} {current : List ℕ} {packed : PackedTail} {moves : List LeafMove}
    (valid : packed.verify t seed.tailWord = true)
    (ok : verifySharpSlicePacked h t seed.tailWord seed.coreEdges seed.crossEdges
      remaining current packed moves targets = true) :
    NodeCovered h t targets seed remaining current := by
  have sound : packed.Valid t seed.tailWord := of_decide_eq_true valid
  rw [verifySharpSlicePacked_eq _ _ _ _ _ _ _ _ _ _ sound] at ok
  exact fun _ found => verifiedSharpSlice_relabel found ok

end Erdos23Enumeration.IndependentCoreLayout
