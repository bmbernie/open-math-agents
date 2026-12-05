import FlagReplayCoreTaggedProof

namespace Erdos23Enumeration

open Finset

private theorem model_fingerprint_eq {k a b : ℕ} (q : Fin k ↪ Fin k)
    (matched : Matches (matrix k a) (matrix k b) q) :
    Erd23Core.patternFingerprint (Erd23Core.matrix k a) =
      Erd23Core.patternFingerprint (Erd23Core.matrix k b) := by
  simp only [core_matrix]
  have perm : (List.ofFn q).Perm (List.finRange k) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.nodup_ofFn.mpr q.injective
    · exact List.nodup_finRange _
    · ext x
      simp only [List.mem_toFinset, List.mem_ofFn, List.mem_finRange, iff_true]
      exact q.equivOfFiniteSelfEmbedding.surjective x
  exact (degreeFingerprint_perm (matrix k a) perm).symm.trans
    (degreeFingerprint_root (matrix k a) (matrix k b) q matched)

theorem model_separated {k a b : ℕ} (models : List ℕ)
    (verified : Erd23Core.checkModelSeparation k models = true)
    (ha : a ∈ models) (hb : b ∈ models) (q : Fin k ↪ Fin k)
    (matched : Matches (matrix k a) (matrix k b) q) :
    a = b := by
  by_contra different
  let signature (word : ℕ) := (word, Erd23Core.patternFingerprint (Erd23Core.matrix k word))
  have outer := List.all_eq_true.mp verified (signature a) (List.mem_map_of_mem ha)
  have inner := List.all_eq_true.mp outer (signature b) (List.mem_map_of_mem hb)
  have same := model_fingerprint_eq q matched
  have empty : Erd23Core.prunedRoots (Erd23Core.matrix k a) (Erd23Core.matrix k b) = [] := by
    apply List.nil_of_isEmpty
    simpa [signature, different, same] using inner
  have exactRoots : Erd23Core.prunedRoots (Erd23Core.matrix k a) (Erd23Core.matrix k b) =
      compactRootLists (matrix k a) k (matrix k b) := by
    rw [core_matrix, core_matrix, ← degreePrunedRoots_eq]
    exact core_rootsWith _ _ _
  rw [exactRoots] at empty
  have mem := (mem_compactRootLists (matrix k a) (matrix k b) (List.ofFn q)).mpr ⟨q, matched, rfl⟩
  simpa only [empty, List.not_mem_nil] using mem

theorem tag_model_separated {h k : ℕ} (models : List ℕ)
    (verified : Erd23Core.checkModelSeparation k models = true)
    (tags : List (Erd23Core.RootTag h)) (recognized : Erd23Core.checkTagLabels models tags = true)
    (word : ℕ) (known : word ∈ models) :
    ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k, Matches (matrix k tag.1) (matrix k word) q → tag.1 = word := by
  intro tag ht q matched
  have modelMem := List.contains_iff_mem.mp (List.all_eq_true.mp recognized tag ht)
  exact model_separated models verified modelMem known q matched

end Erdos23Enumeration
