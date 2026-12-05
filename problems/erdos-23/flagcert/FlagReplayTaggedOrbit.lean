import FlagReplayCoreTaggedProof
import FlagReplayCoreTagModels
import ExecutableOrbitCoefficients

namespace Erdos23Enumeration

open Finset
set_option maxHeartbeats 900000

private theorem sum_reorder_autos (n : ℕ) (A : AdjMatrix h) (P : AdjMatrix k)
    (sym : Symmetric A) (base : Fin k ↪ Fin h) (coeff : ℕ → ℕ → ℤ) :
    ((compactRootLists P k P).map fun pos =>
      compactMomentTwoTerm n A (Erd23Core.reorder (List.ofFn base) pos) coeff).sum =
      compactMomentTwoTerm n A (List.ofFn base) (averagedTwoCoefficients P coeff) := by
  rw [sum_compactAutos]
  calc
    _ = ∑ p : RootAutomorphism P, compactMomentTwoTerm n A (List.ofFn base)
        (fun a b => coeff (permuteTwoFlagCode p.1 a) (permuteTwoFlagCode p.1 b)) := by
      apply sum_congr rfl
      intro p _
      change compactMomentTwoTerm n A (Erd23Core.reorder (List.ofFn base)
        (List.ofFn p.1.toEmbedding)) coeff = _
      rw [reorder_embeddings, compactMomentTwoTerm_perm n sym]
    _ = _ := compactMomentTwoTerm_sum n A (List.ofFn base)
      (fun (p : RootAutomorphism P) a b => coeff (permuteTwoFlagCode p.1 a) (permuteTwoFlagCode p.1 b))
private theorem sum_tagged_auto_expansion (n : ℕ) (A : AdjMatrix h) (word : ℕ)
    (sym : Symmetric A) (tags : List (Erd23Core.RootTag h)) (coeff : ℕ → ℕ → ℤ)
    (valid : ∀ tag ∈ tags, Erd23Core.checkRootTag A k tag = true) :
    ((Erd23Core.taggedRoots tags word (compactRootLists (matrix k word) k (matrix k word))).map
      (fun root => compactMomentTwoTerm n A root coeff)).sum =
    ((Erd23Core.taggedRepresentatives tags word).map
      (fun root => compactMomentTwoTerm n A root (averagedTwoCoefficients (matrix k word) coeff))).sum := by
  induction tags with
  | nil => rfl
  | cons tag tail ih =>
    have ht := valid tag (List.mem_cons_self ..)
    have rest : ∀ item ∈ tail, Erd23Core.checkRootTag A k item = true :=
      fun item mem => valid item (List.mem_cons_of_mem _ mem)
    unfold Erd23Core.taggedRoots Erd23Core.taggedRepresentatives at ih ⊢
    by_cases hw : tag.1 = word
    · have hb : (tag.1 == word) = true := beq_iff_eq.mpr hw
      simp only [List.flatMap_cons, if_pos hw, List.map_append, List.sum_append, List.filter_cons,
        hb, if_true, List.map_cons, List.sum_cons, ih rest]
      obtain ⟨r, _, eq⟩ := rootTag_witness A tag ht
      rw [← eq, List.map_map]
      exact congrArg (fun z => z + _) (sum_reorder_autos n A (matrix k word) sym r coeff)
    · have hb : (tag.1 == word) = false := by simpa using hw
      simp only [List.flatMap_cons, if_neg hw, List.nil_append, List.filter_cons, hb, Bool.false_eq_true,
        if_false, ih rest]

private theorem tagged_core_score (n : ℕ) (A : AdjMatrix h) (k : ℕ) (roots : List (List (Fin h)))
    (orbit : ℕ → ℕ → ℤ) :
    Erd23Core.orbitGramRoots n A k roots orbit =
      ((h-(k+4)).descFactorial (h-(k+4)) : ℤ) *
        (roots.map fun root => compactMomentTwoTerm n A root orbit).sum := by
  unfold Erd23Core.orbitGramRoots
  simp only [core_descFactorial, core_weightedScore, core_twoKeys, core_pairFactor]
  change ((h-(k+4)).descFactorial (h-(k+4)) : ℤ) *
    aggregateMomentTwoRootsIndexed n A roots orbit 8 (fun (a,b) => 31*a+b) = _
  rw [aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq]

/-- Score two-extension flags on checked representatives of the unlabelled root footprints. -/
theorem orbitGramRoots_tagged_eq (n : ℕ) (A : AdjMatrix h) (word : ℕ)
    (sym : Symmetric A) (tags : List (Erd23Core.RootTag h))
    (tagOK : Erd23Core.checkFootprintTags A k tags = true)
    (separate : ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k,
      Matches (matrix k tag.1) (matrix k word) q → tag.1 = word)
    (coeff orbit : ℕ → ℕ → ℤ)
    (orbitOK : orbit = averagedTwoCoefficients (matrix k word) coeff) :
    Erd23Core.orbitGramRoots n A k (Erd23Core.taggedRepresentatives tags word) orbit =
      fastOrbitBlock n A (matrix k word) (listAveragedTwo (matrix k word) coeff) := by
  have ordinary : (Erd23Core.taggedRoots tags word (compactRootLists (matrix k word) k (matrix k word))).Perm
      (compactRootLists A k (matrix k word)) := taggedRoots_perm A tags tagOK word _ rfl separate
  have valid (tag) (ht : tag ∈ tags) := checked_tag_Valid A tags tagOK ht
  rw [tagged_core_score, orbitOK, ← sum_tagged_auto_expansion n A word sym tags coeff valid]
  rw [(ordinary.map (fun root => compactMomentTwoTerm n A root coeff)).sum_eq]
  unfold fastOrbitBlock
  rw [aggregateMomentTwoRootsIndexed_eq, aggregateMomentTwoRoots_eq, fastRootRepresentatives_eq]
  have orbitAveraged : listAveragedTwo (matrix k word) coeff =
      averagedTwoCoefficients (matrix k word) coeff :=
    funext fun a => funext (listAveragedTwo_eq (matrix k word) coeff a)
  rw [orbitAveraged, sum_compactRootLists, sum_compactRepresentatives]
  rw [Subsingleton.elim (matchingFintype A k (matrix k word))
    (inferInstance : Fintype (MatchingRoot A (matrix k word)))]
  rw [compactMomentTwoSum_eq_representatives n sym _
    (representativeFinset_unique A _) (representativeFinset_complete A _)]

end Erdos23Enumeration



