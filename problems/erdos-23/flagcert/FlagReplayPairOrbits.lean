import FlagReplayCorePair
import FlagReplayCoreTaggedProof
import ExecutableOrbitCoefficients

namespace Erd23Core

def relabelOutsideKey (positions : List (Fin k)) (key : OutsideKey) : OutsideKey :=
  { key with
    left := relabelProfile positions key.left
    right := relabelProfile positions key.right }

/-- Construct an outside profile once per footprint and relabel the profile for each root order. -/
def pairScoreOnRepresentatives (A : Matrix h) (reps : List (List (Fin h)))
    (autos : List (List (Fin k))) (rows : List (Nat × (OutsideKey → Int))) : Int :=
  let keys := reps.flatMap fun root =>
    autos.map fun positions => relabelOutsideKey positions (outsideKey A root)
  weightedScore (keys.map fun key => (key, 1))
    (fun key => (rows.map fun (w, row) => (w : Int) * row key).sum)
    6 (fun key => (31 * key.left + key.right) * 4 + 2 * key.forward.toNat + key.backward.toNat)

/-- Score all root orders with one fixed pair of outside profiles. -/
def pairOrbitKeyScore (autos : List (List (Fin k))) (rows : List (Nat × (OutsideKey → Int)))
    (key : OutsideKey) : Int :=
  weightedScore (autos.map fun positions => (relabelOutsideKey positions key, 1))
    (fun key => (rows.map fun (w, row) => (w : Int) * row key).sum)
    6 (fun key => (31 * key.left + key.right) * 4 + 2 * key.forward.toNat + key.backward.toNat)

end Erd23Core

namespace Erdos23Enumeration

open Finset

theorem pairScoreOnRepresentatives_eq_sum (A : AdjMatrix h) (reps : List (List (Fin h)))
    (autos : List (List (Fin k))) (rows : List (ℕ × (Erd23Core.OutsideKey → ℤ))) :
    Erd23Core.pairScoreOnRepresentatives A reps autos rows =
      (reps.map fun root => Erd23Core.pairOrbitKeyScore autos rows (Erd23Core.outsideKey A root)).sum := by
  simp only [Erd23Core.pairScoreOnRepresentatives, Erd23Core.pairOrbitKeyScore,
    weightedScore_asSum, List.map_map, Function.comp_def]
  induction reps with
  | nil => rfl
  | cons root tail ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
      List.sum_cons, List.map_map, Function.comp_def, ih]

private theorem outsideKey_reorder (A : AdjMatrix h) (r : Fin k ↪ Fin h)
    (p : Equiv.Perm (Fin k)) :
    Erd23Core.outsideKey A (Erd23Core.reorder (List.ofFn r) (List.ofFn p)) =
      Erd23Core.relabelOutsideKey (List.ofFn p) (Erd23Core.outsideKey A (List.ofFn r)) := by
  change Erd23Core.outsideKey A
    (Erd23Core.reorder (List.ofFn r) (List.ofFn p.toEmbedding)) = _
  rw [reorder_embeddings]
  unfold Erd23Core.outsideKey
  change (match compactOutside (List.ofFn (p.toEmbedding.trans r)) with
    | x :: y :: _ => Erd23Core.OutsideKey.mk
        (compactProfileCode A _ x) (compactProfileCode A _ y) (A x y) (A y x)
    | _ => Erd23Core.OutsideKey.mk 0 0 false false) = _
  have keyBase : Erd23Core.outside (List.ofFn r) = compactOutside (List.ofFn r) := rfl
  rw [compactOutside_perm, keyBase]
  generalize compactOutside (List.ofFn r) = xs
  have zero : ∀ ps : List (Fin k), Erd23Core.relabelProfile ps 0 = 0 := by
    intro ps
    induction ps with
    | nil => rfl
    | cons j ps ih =>
      change Erd23Core.bit ((0 : ℕ).testBit j.val) (Erd23Core.relabelProfile ps 0) = 0
      simp [ih, Erd23Core.bit]
  cases xs with
  | nil => simp [Erd23Core.relabelOutsideKey, zero]
  | cons x xs =>
    cases xs with
    | nil => simp [Erd23Core.relabelOutsideKey, zero]
    | cons y xs =>
      simp only [Erd23Core.relabelOutsideKey, compactProfileCode_perm]
      have relabel (v : ℕ) : Erd23Core.relabelProfile (List.ofFn p) v = permuteProfileCode p v :=
        permuteProfileList_ofFn p v
      rw [relabel, relabel]
      rfl

theorem pairScoreOnRepresentatives_eq (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (rows : List (ℕ × (Erd23Core.OutsideKey → ℤ))) :
    Erd23Core.pairScoreOnRepresentatives A (Erd23Core.taggedRepresentatives tags word) autos rows =
      Erd23Core.pairScoreFromRoots A (Erd23Core.taggedRoots tags word autos) rows := by
  let score (key : Erd23Core.OutsideKey) := (rows.map fun (w, row) => (w : ℤ) * row key).sum
  have valid (tag : Erd23Core.RootTag h) (mem : tag ∈ tags) :
      Erd23Core.checkRootTag A k tag = true := checked_tag_Valid A tags verified mem
  rw [Erd23Core.pairScoreOnRepresentatives, Erd23Core.pairScoreFromRoots,
    weightedScore_asSum, weightedScore_asSum]
  simp only [List.map_map, Function.comp_def, one_mul]
  change ((Erd23Core.taggedRepresentatives tags word).flatMap _ |>.map score).sum =
    ((Erd23Core.taggedRoots tags word autos).map (score ∘ Erd23Core.outsideKey A)).sum
  clear verified
  induction tags with
  | nil => rfl
  | cons tag tail ih =>
    have ht := valid tag (List.mem_cons_self ..)
    have rest : ∀ item ∈ tail, Erd23Core.checkRootTag A k item = true :=
      fun item mem => valid item (List.mem_cons_of_mem _ mem)
    unfold Erd23Core.taggedRepresentatives Erd23Core.taggedRoots at ih ⊢
    by_cases hw : tag.1 = word
    · have hb : (tag.1 == word) = true := beq_iff_eq.mpr hw
      simp only [List.filter_cons, hb, if_true, List.map_cons, List.flatMap_cons, if_pos hw,
        List.map_append, List.sum_append, List.map_map, ih rest]
      obtain ⟨r, _, eq⟩ := rootTag_witness A tag ht
      apply congrArg (fun z => z + _)
      rw [← eq, autOK, sum_compactAutos, sum_compactAutos]
      exact sum_congr rfl fun p _ => congrArg score (outsideKey_reorder A r p.1).symm
    · have hb : (tag.1 == word) = false := by simpa using hw
      simp only [List.filter_cons, hb, Bool.false_eq_true, if_false, List.flatMap_cons,
        if_neg hw, List.nil_append, ih rest]

end Erdos23Enumeration
