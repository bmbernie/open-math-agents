import FlagReplayCoreProof
import FlagReplayCoreSieve

namespace Erdos23Enumeration

theorem sublist_mem_subsets {xs ys : List α} (sub : ys.Sublist xs) :
    ys ∈ Erd23Core.subsets ys.length xs := by
  induction sub with
  | slnil => simp [Erd23Core.subsets]
  | @cons ys xs x hs ih =>
    cases ys with
    | nil => simp [Erd23Core.subsets]
    | cons y ys =>
      exact List.mem_append_right _ ih
  | @cons_cons ys xs x hs ih =>
    exact List.mem_append_left _ (List.mem_map_of_mem ih)

theorem degreeFingerprint_perm (A : AdjMatrix h) {xs ys : List (Fin h)}
    (perm : xs.Perm ys) : Erd23Core.degreeFingerprint A xs = Erd23Core.degreeFingerprint A ys := by
  unfold Erd23Core.degreeFingerprint
  have count (v : Fin h) : xs.countP (A v) = ys.countP (A v) := perm.countP_eq (A v)
  simp only [count]
  exact (perm.map _).sum_eq

theorem degreeFingerprint_root (A : AdjMatrix h) (P : AdjMatrix k)
    (e : Fin k ↪ Fin h) (matched : Matches A P e) :
    Erd23Core.degreeFingerprint A (List.ofFn e) = Erd23Core.patternFingerprint P := by
  have edges (i j : Fin k) : A (e i) (e j) = P i j := matched i j
  simp only [Erd23Core.patternFingerprint, Erd23Core.degreeFingerprint, List.ofFn_eq_map,
    List.map_map, Function.comp_def, List.countP_map, edges]

theorem true_sieve_of_matches (A : AdjMatrix h) (P : AdjMatrix k)
    (e : Fin k ↪ Fin h) (matched : Matches A P e) :
    Erd23Core.zeroSieve A P = true := by
  let vertices := (List.finRange h).filter ((List.ofFn e).contains)
  have perm : (List.ofFn e).Perm vertices := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.nodup_ofFn.mpr e.injective
    · exact (List.nodup_finRange _).filter _
    · ext v
      simp [vertices]
  have length : vertices.length = k := by simpa using perm.length_eq.symm
  have sub : vertices.Sublist (List.finRange h) := List.filter_sublist
  have found := sublist_mem_subsets sub
  rw [length] at found
  unfold Erd23Core.zeroSieve Erd23Core.fingerprintBank
  apply List.contains_iff_mem.mpr
  apply List.mem_map.mpr
  exact ⟨vertices, found, (degreeFingerprint_perm A perm).symm.trans (degreeFingerprint_root A P e matched)⟩

theorem core_prunedRoots_empty_of_sieve_false (A : AdjMatrix h) (P : AdjMatrix k)
    (absent : Erd23Core.zeroSieve A P = false) :
    Erd23Core.prunedRoots A P = [] := by
  have exactRoots : Erd23Core.prunedRoots A P = compactRootLists A k P := by
    rw [← degreePrunedRoots_eq]
    exact core_rootsWith A P _
  rw [exactRoots]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro r mem
  obtain ⟨e, matched, _⟩ := (mem_compactRootLists A P r).mp mem
  have found := true_sieve_of_matches A P e matched
  rw [absent] at found
  contradiction

theorem core_pairScore_zero_of_sieve_false (A : AdjMatrix h) (P : AdjMatrix k)
    (data : List (ℕ × (Erd23Core.OutsideKey → ℤ))) (absent : Erd23Core.zeroSieve A P = false) :
    Erd23Core.pairScore A P data = 0 := by
  rw [Erd23Core.pairScore, core_prunedRoots_empty_of_sieve_false A P absent]
  simp [Erd23Core.pairScoreFromRoots, weightedScore_asSum]

theorem core_plainScore_zero_of_sieve_false (A : AdjMatrix h) (P : AdjMatrix k)
    (data : List (ℕ × (List (Fin h) → ℤ))) (absent : Erd23Core.zeroSieve A P = false) :
    Erd23Core.plainScore A P data = 0 := by
  simp [Erd23Core.plainScore, core_prunedRoots_empty_of_sieve_false A P absent]

end Erdos23Enumeration

