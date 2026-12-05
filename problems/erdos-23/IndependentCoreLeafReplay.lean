import IndependentCoreCensus
import IndependentCoreWord

/-! Verify canonical relabelings of generated sharp core words. -/

namespace Erdos23Enumeration.IndependentCoreLayout

structure LeafMove where
  profileCode : ℕ
  sourceWord : ℕ
  targetIndex : ℕ
  permutation : ℕ

def coreProfileCode (h : ℕ) (profiles : List ℕ) : ℕ :=
  profiles.foldl (fun code profile => code * 2^h + profile) 0

def verifyLeaf (h t tailWord : ℕ) (profiles : List ℕ)
    (moves : List LeafMove) (targets : GraphWordTable) : Bool :=
  let key := coreProfileCode h profiles
  match moves.find? (fun move => move.profileCode == key) with
  | none => false
  | some move =>
    match targets.lookup move.targetIndex with
    | none => false
    | some target =>
      decide (encodedCoreWord h t tailWord profiles = move.sourceWord) &&
        decide (validPerm 13 (by decide) move.sourceWord target move.permutation)

theorem verifiedLeaf_relabel {h t tailWord : ℕ} {profiles : List ℕ}
    {moves : List LeafMove} {targets : GraphWordTable}
    (valid : verifyLeaf h t tailWord profiles moves targets = true) :
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t tailWord profiles)) order = matrix 13 target := by
  cases found : moves.find? (fun move => move.profileCode == coreProfileCode h profiles) with
  | none => simp [verifyLeaf, found] at valid
  | some move =>
    cases checked : targets.lookup move.targetIndex with
    | none => simp [verifyLeaf, found, checked] at valid
    | some target =>
      have fit : move.targetIndex < targets.count := by
        by_contra outOfRange
        simp [GraphWordTable.lookup, outOfRange] at checked
      have targetFit : move.targetIndex < targets.maskArray.size := by simpa using fit
      have entry : targets.maskArray[move.targetIndex] = target := by
        simpa only [GraphWordTable.lookup, fit, if_true, Option.some.injEq,
          GraphWordTable.word_eq_getElem] using checked
      have replay : encodedCoreWord h t tailWord profiles = move.sourceWord ∧
          validPerm 13 (by decide) move.sourceWord target move.permutation := by
        simpa [verifyLeaf, found, checked] using valid
      rw [replay.1]
      have replay := replay.2
      obtain ⟨inj, eq⟩ := replay
      let p := decodePerm 13 (by decide) move.permutation
      let order : Equiv.Perm (Fin 13) := Equiv.ofBijective p ⟨inj, Finite.injective_iff_surjective.mp inj⟩
      refine ⟨target, entry ▸ Array.getElem_mem_toList targetFit, order, ?_⟩
      funext i j
      exact eq i j

def verifySharpSlice (h t tailWord e K remaining : ℕ) (current : List ℕ)
    (moves : List LeafMove) (targets : GraphWordTable) : Bool :=
  let tail := matrix t tailWord
  (generateProfiles (tailChoices h tail) (keepCorePrefix h tail e K) remaining current).all
    (fun profiles => verifyLeaf h t tailWord profiles moves targets)

theorem verifiedSharpSlice_relabel {h t tailWord e K remaining : ℕ} {current profiles : List ℕ}
    {moves : List LeafMove} {targets : GraphWordTable}
    (inSlice : profiles ∈ generateProfiles (tailChoices h (matrix t tailWord))
      (keepCorePrefix h (matrix t tailWord) e K) remaining current)
    (checked : verifySharpSlice h t tailWord e K remaining current moves targets = true) :
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t tailWord profiles)) order = matrix 13 target :=
  verifiedLeaf_relabel (List.all_eq_true.mp checked profiles inSlice)

/-- Replay with list traversals for the tested prefix bounds and column choices. -/
def verifySharpSliceList (h t tailWord e K remaining : ℕ) (current : List ℕ)
    (moves : List LeafMove) (targets : GraphWordTable) : Bool :=
  let tail := matrix t tailWord
  (generateProfiles (tailChoicesList h tail) (keepCorePrefixList h tail e K) remaining current).all
    (fun profiles => verifyLeaf h t tailWord profiles moves targets)

theorem verifySharpSliceList_eq (h t tailWord e K remaining : ℕ) (current : List ℕ)
    (moves : List LeafMove) (targets : GraphWordTable) :
    verifySharpSliceList h t tailWord e K remaining current moves targets =
      verifySharpSlice h t tailWord e K remaining current moves targets := by
  unfold verifySharpSliceList verifySharpSlice
  dsimp only
  rw [show tailChoicesList h (matrix t tailWord) = tailChoices h (matrix t tailWord)
      from funext (tailChoicesList_eq h _),
    show keepCorePrefixList h (matrix t tailWord) e K = keepCorePrefix h (matrix t tailWord) e K
      from funext (keepCorePrefixList_eq h _ e K)]

theorem verifiedSharpSliceList_relabel {h t tailWord e K remaining : ℕ} {current profiles : List ℕ}
    {moves : List LeafMove} {targets : GraphWordTable}
    (inSlice : profiles ∈ generateProfiles (tailChoices h (matrix t tailWord))
      (keepCorePrefix h (matrix t tailWord) e K) remaining current)
    (checked : verifySharpSliceList h t tailWord e K remaining current moves targets = true) :
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t tailWord profiles)) order = matrix 13 target := by
  rw [verifySharpSliceList_eq] at checked
  exact verifiedSharpSlice_relabel inSlice checked

theorem verifiedSharpSeed_relabel {h t tailWord e K depth : ℕ} {profiles : List ℕ}
    {targets : GraphWordTable} (depthLe : depth ≤ t)
    (generated : profiles ∈ sharpAssignments h (matrix t tailWord) e K)
    (perPrefix : ∀ current ∈ generateProfiles (tailChoices h (matrix t tailWord))
      (keepCorePrefix h (matrix t tailWord) e K) depth [],
      ∃ moves, verifySharpSlice h t tailWord e K (t-depth) current moves targets = true) :
    ∃ target ∈ targets.maskArray.toList, ∃ order : Equiv.Perm (Fin 13),
      relabel (matrix 13 (encodedCoreWord h t tailWord profiles)) order = matrix 13 target := by
  unfold sharpAssignments at generated
  have countEq : depth + (t - depth) = t := Nat.add_sub_of_le depthLe
  let choices := tailChoices h (matrix t tailWord)
  let keep := keepCorePrefix h (matrix t tailWord) e K
  have split : generateProfiles choices keep t [] =
      (generateProfiles choices keep depth []).flatMap (generateProfiles choices keep (t-depth)) :=
    (congrArg (fun n => generateProfiles choices keep n []) countEq.symm).trans
      (generateProfiles_split choices keep depth (t-depth) [])
  change profiles ∈ generateProfiles choices keep t [] at generated
  rw [split] at generated
  obtain ⟨current, hp, done⟩ := List.mem_flatMap.mp generated
  obtain ⟨moves, ok⟩ := perPrefix current hp
  exact verifiedSharpSlice_relabel done ok

end Erdos23Enumeration.IndependentCoreLayout
