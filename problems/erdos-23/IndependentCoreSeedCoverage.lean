import IndependentCoreLeafReplay
import IndependentCoreTailReplay

/-! Assemble the checked sharp-profile searches across tail seeds. -/

namespace Erdos23Enumeration.IndependentCoreLayout

open Finset N5Reduction.IndependentCoreSlope

/-- Every retained profile list from this seed has a verified representative. -/
def SeedCovered (h t : ℕ) (targets : GraphWordTable) (seed : SharpTailSeed) : Prop :=
  ∀ profiles ∈ sharpAssignments h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges,
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t seed.tailWord profiles)) order = matrix 13 target

theorem seedCovered_of_list_slice {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {moves : List LeafMove}
    (ok : verifySharpSliceList h t seed.tailWord seed.coreEdges seed.crossEdges t [] moves targets =
      true) : SeedCovered h t targets seed := by
  intro profiles found
  exact verifiedSharpSliceList_relabel found ok

theorem seedsCovered_nil (h t : ℕ) (targets : GraphWordTable) :
    ∀ seed ∈ ([] : List SharpTailSeed), SeedCovered h t targets seed := by
  intro seed impossible
  cases impossible

theorem seedsCovered_cons {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {seeds : List SharpTailSeed} (head : SeedCovered h t targets seed)
    (tail : ∀ seed ∈ seeds, SeedCovered h t targets seed) :
    ∀ s ∈ seed :: seeds, SeedCovered h t targets s := by
  intro s hs
  rcases List.mem_cons.mp hs with rfl | inTail
  · exact head
  · exact tail s inTail

theorem seedsCovered_append {h t : ℕ} {targets : GraphWordTable} {xs ys : List SharpTailSeed}
    (left : ∀ seed ∈ xs, SeedCovered h t targets seed)
    (right : ∀ seed ∈ ys, SeedCovered h t targets seed) :
    ∀ s ∈ xs ++ ys, SeedCovered h t targets s := fun s mem =>
  (List.mem_append.mp mem).elim (left s) (right s)

/-- The list-backed search through a prescribed prefix depth. -/
def seedPrefixes (h t : ℕ) (seed : SharpTailSeed) (depth : ℕ) : List (List ℕ) :=
  let tail := matrix t seed.tailWord
  generateProfiles (tailChoicesList h tail)
    (keepCorePrefixList h tail seed.coreEdges seed.crossEdges) depth []

theorem seedPrefixes_eq (h t : ℕ) (seed : SharpTailSeed) (depth : ℕ) :
    seedPrefixes h t seed depth = generateProfiles (tailChoices h (matrix t seed.tailWord))
      (keepCorePrefix h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges) depth [] := by
  unfold seedPrefixes
  dsimp only
  rw [show tailChoicesList h (matrix t seed.tailWord) = tailChoices h (matrix t seed.tailWord)
      from funext (tailChoicesList_eq h _),
    show keepCorePrefixList h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges =
      keepCorePrefix h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges
      from funext (keepCorePrefixList_eq h _ _ _)]

def PrefixCovered (h t : ℕ) (targets : GraphWordTable) (seed : SharpTailSeed)
    (depth : ℕ) (current : List ℕ) : Prop :=
  ∃ moves, verifySharpSliceList h t seed.tailWord seed.coreEdges seed.crossEdges
    (t-depth) current moves targets = true

theorem prefixesCovered_nil (h t : ℕ) (targets : GraphWordTable) (seed : SharpTailSeed) (depth : ℕ) :
    ∀ current ∈ ([] : List (List ℕ)), PrefixCovered h t targets seed depth current := by
  intro p impossible
  cases impossible

theorem prefixesCovered_cons {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {depth : ℕ} {current : List ℕ} {prefixes : List (List ℕ)}
    (head : PrefixCovered h t targets seed depth current)
    (tail : ∀ p ∈ prefixes, PrefixCovered h t targets seed depth p) :
    ∀ p ∈ current :: prefixes, PrefixCovered h t targets seed depth p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | inTail
  · exact head
  · exact tail p inTail

theorem seedCovered_of_prefixes {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {depth : ℕ} {prefixes : List (List ℕ)}
    (depthLe : depth ≤ t)
    (allPrefixes : (seedPrefixes h t seed depth).all prefixes.contains = true)
    (checked : ∀ current ∈ prefixes, PrefixCovered h t targets seed depth current) :
    SeedCovered h t targets seed := by
  intro profiles generated
  apply verifiedSharpSeed_relabel depthLe generated
  intro current hp
  rw [← seedPrefixes_eq] at hp
  have inProof : current ∈ prefixes := List.contains_iff_mem.mp (List.all_eq_true.mp allPrefixes _ hp)
  obtain ⟨moves, ok⟩ := checked current inProof
  exact ⟨moves, by rwa [verifySharpSliceList_eq] at ok⟩

/-- Verify a search subtree that begins at an arbitrary prefix. -/
def NodeCovered (h t : ℕ) (targets : GraphWordTable) (seed : SharpTailSeed)
    (remaining : ℕ) (current : List ℕ) : Prop :=
  ∀ profiles ∈ generateProfiles (tailChoices h (matrix t seed.tailWord))
      (keepCorePrefix h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges)
      remaining current,
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t seed.tailWord profiles)) order = matrix 13 target

theorem nodeCovered_of_slice {h t : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {remaining : ℕ} {current : List ℕ} {moves : List LeafMove}
    (ok : verifySharpSliceList h t seed.tailWord seed.coreEdges seed.crossEdges
      remaining current moves targets = true) :
    NodeCovered h t targets seed remaining current :=
  fun _ found => verifiedSharpSliceList_relabel found ok

def nodeChildren (h t : ℕ) (seed : SharpTailSeed) (current : List ℕ) : List (List ℕ) :=
  let tail := matrix t seed.tailWord
  (generateProfiles (tailChoicesList h tail)
    (keepCorePrefixList h tail seed.coreEdges seed.crossEdges) 1 current)

theorem nodeChildren_eq (h t : ℕ) (seed : SharpTailSeed) (current : List ℕ) :
    nodeChildren h t seed current = generateProfiles (tailChoices h (matrix t seed.tailWord))
      (keepCorePrefix h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges) 1 current := by
  unfold nodeChildren
  dsimp only
  rw [show tailChoicesList h (matrix t seed.tailWord) = tailChoices h (matrix t seed.tailWord)
      from funext (tailChoicesList_eq h _),
    show keepCorePrefixList h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges =
      keepCorePrefix h (matrix t seed.tailWord) seed.coreEdges seed.crossEdges
      from funext (keepCorePrefixList_eq h _ _ _)]

theorem nodeCovered_branch {h t r : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {current : List ℕ} {children : List (List ℕ)}
    (exhausted : (nodeChildren h t seed current).all children.contains = true)
    (checked : ∀ p ∈ children, NodeCovered h t targets seed r p) :
    NodeCovered h t targets seed (r+1) current := by
  intro profiles generated
  change profiles ∈ generateProfiles _ _ (r + 1) current at generated
  rw [Nat.add_comm r 1, generateProfiles_split, List.mem_flatMap] at generated
  obtain ⟨child, hchild, found⟩ := generated
  rw [← nodeChildren_eq] at hchild
  have inProof : child ∈ children :=
    List.contains_iff_mem.mp (List.all_eq_true.mp exhausted _ hchild)
  exact checked child inProof profiles found

theorem nodesCovered_nil (h t : ℕ) (targets : GraphWordTable) (seed : SharpTailSeed) (r : ℕ) :
    ∀ p ∈ ([] : List (List ℕ)), NodeCovered h t targets seed r p := by
  intro p impossible
  cases impossible

theorem nodesCovered_cons {h t r : ℕ} {targets : GraphWordTable} {seed : SharpTailSeed}
    {current : List ℕ} {children : List (List ℕ)}
    (head : NodeCovered h t targets seed r current)
    (tail : ∀ p ∈ children, NodeCovered h t targets seed r p) :
    ∀ p ∈ current :: children, NodeCovered h t targets seed r p := by
  intro p hp
  rcases List.mem_cons.mp hp with rfl | inTail
  · exact head
  · exact tail p inTail

def countEdges (t word : ℕ) : ℕ :=
  ((List.range t).map fun j => ((List.range j).filter (fun i => adj word i j)).length).sum

private theorem countColumn (word n : ℕ) :
    ((List.range n).filter (fun i => adj word i n)).length =
      degree (matrix (n + 1) word) (Fin.last n) := by
  have count (f : ℕ → Bool) : ((List.range n).filter f).length =
      ∑ i : Fin n, if f i.val then 1 else 0 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.filter_append, List.length_append, Fin.sum_univ_castSucc, ih]
      cases h : f n <;> simp [h]
  have loopless : matrix (n + 1) word (Fin.last n) (Fin.last n) = false := by
    simp [matrix, adj]
  rw [count, degree, Fin.sum_univ_castSucc, loopless]
  simp only [matrix, Fin.val_last, Fin.val_castSucc, Bool.false_eq_true, if_false, add_zero]
  apply sum_congr rfl
  intro i _
  exact congrArg (fun b : Bool => if b then (1 : ℕ) else 0) (adj_symm word i.val n)

theorem countEdges_eq (t word : ℕ) : 2 * countEdges t word = orderedEdges (matrix t word) := by
  induction t with
  | zero => simp [countEdges, orderedEdges]
  | succ n ih =>
    have step : countEdges (n + 1) word = countEdges n word +
        ((List.range n).filter (fun i => adj word i n)).length := by
      simp [countEdges, List.range_succ, List.map_append, List.sum_append]
    have old : restrictLast (matrix (n + 1) word) = matrix n word := rfl
    rw [step, Nat.mul_add, ih, countColumn, orderedEdges_restrictLast, old]
    · exact fun i j => adj_symm _ _ _
    · intro i
      simp [matrix, adj]

/-- Compute the tail seeds for one core edge count by scanning the upper triangular word. -/
def seedsFor (h t e : ℕ) (words : List ℕ) : List SharpTailSeed :=
  words.filterMap fun word =>
    let K := e - countEdges t word
    if candidateProfile e h K then some ⟨e, word, K⟩ else none

theorem seedsFor_append (h t e : ℕ) (xs ys : List ℕ) :
    seedsFor h t e (xs ++ ys) = seedsFor h t e xs ++ seedsFor h t e ys := by
  simp only [seedsFor, List.filterMap_append]

theorem seedsFor_drop_split (h t e : ℕ) (words : List ℕ) (first count : ℕ) :
    seedsFor h t e (words.drop first) =
      seedsFor h t e ((words.drop first).take count) ++
        seedsFor h t e (words.drop (first + count)) := by
  rw [← List.drop_drop, ← seedsFor_append, List.take_append_drop]

theorem seed_mem_seedsFor {h t e word : ℕ} {words : List ℕ} (hw : word ∈ words)
    (ok : candidateProfile e h (e - orderedEdges (matrix t word) / 2)) :
    ⟨e, word, e - orderedEdges (matrix t word) / 2⟩ ∈ seedsFor h t e words := by
  have hc : orderedEdges (matrix t word) / 2 = countEdges t word := by
    rw [← countEdges_eq]
    omega
  rw [hc] at ok ⊢
  exact List.mem_filterMap.mpr ⟨word, hw, by simp [ok]⟩

end Erdos23Enumeration.IndependentCoreLayout
