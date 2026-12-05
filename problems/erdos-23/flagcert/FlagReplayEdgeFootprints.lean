import FlagReplayCorePlain
import FlagReplayCoreTaggedProof
import IndependentFootprintReplay

namespace Erdos23Enumeration

open Finset

theorem core_edgeTerm_perm (A : AdjMatrix h) (P : AdjMatrix k) (sign R threshold : ℤ)
    {xs ys : List (Fin h)} (perm : xs.Perm ys) :
    Erd23Core.edgeTerm A xs P sign R threshold = Erd23Core.edgeTerm A ys P sign R threshold := by
  have outside : Erd23Core.outside xs = Erd23Core.outside ys := by
    unfold Erd23Core.outside
    apply congrArg (fun test => (List.finRange h).filter test)
    funext x
    apply congrArg Bool.not
    exact Bool.eq_iff_iff.mpr (by simpa using perm.mem_iff (a := x))
  have cross (x : Fin h) :
      (xs.map (fun y => if A y x then sign else 0)).sum =
        (ys.map (fun y => if A y x then sign else 0)).sum :=
    (perm.map _).sum_eq
  simp only [Erd23Core.edgeTerm, outside, cross]

private def footprintOrder (U : Finset (Fin h)) : List (Fin h) :=
  (List.finRange h).filter fun v => decide (v ∈ U)

/-- Evaluate an edge row at an independent root by visiting each vertex set once. -/
def edgeScoreOnEdgelessFootprints (A : AdjMatrix h) (k weight : ℕ)
    (sign R threshold : ℤ) : ℤ :=
  (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints A k,
    (weight : ℤ) * (Erd23Core.descFactorial (h - (k + 2)) (h - (k + 2)) : ℤ) *
      Erd23Core.edgeTerm A (footprintOrder U) (Erd23Core.matrix k 0) sign R threshold

theorem plainScore_emptyEdge_eq (A : AdjMatrix h) (k weight : ℕ) (sign R threshold : ℤ) :
    Erd23Core.plainScore A (Erd23Core.matrix k 0)
      [(weight, fun r => Erd23Core.edgeTerm A r (Erd23Core.matrix k 0) sign R threshold)] =
      edgeScoreOnEdgelessFootprints A k weight sign R threshold := by
  let remaining := h - (k + 2)
  let f (xs : List (Fin h)) := (weight : ℤ) * (Erd23Core.descFactorial remaining remaining : ℤ) *
    Erd23Core.edgeTerm A xs (Erd23Core.matrix k 0) sign R threshold
  have roots : Erd23Core.prunedRoots A (Erd23Core.matrix k 0) = compactRootLists A k (matrix k 0) := by
    rw [core_matrix, ← degreePrunedRoots_eq]
    exact core_rootsWith A (matrix k 0) _
  unfold Erd23Core.plainScore edgeScoreOnEdgelessFootprints
  rw [roots]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
  change ((compactRootLists A k (matrix k 0)).map f).sum =
    (k.factorial : ℤ) * ∑ U ∈ edgelessFootprints A k, f (footprintOrder U)
  rw [sum_compactRootLists, ← sum_edgelessFootprints]
  rw [Subsingleton.elim (matchingFintype A k (matrix k 0))
    (inferInstance : Fintype (MatchingRoot A (matrix k 0)))]
  apply sum_congr rfl
  intro r _
  have orders : (List.ofFn r.1).Perm (footprintOrder (rootFootprint r.1)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.nodup_ofFn_ofInjective r.1.injective
    · exact (List.nodup_finRange _).filter _
    · ext x
      simp [footprintOrder, rootFootprint, List.mem_ofFn']
  exact congrArg (fun x => _ * x) (core_edgeTerm_perm A (Erd23Core.matrix k 0) sign R threshold orders)

private theorem ofFn_reorder_perm (r : Fin k ↪ Fin h) (p : Fin k ↪ Fin k) :
    (List.ofFn (p.trans r)).Perm (List.ofFn r) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact List.nodup_ofFn_ofInjective (p.trans r).injective
  · exact List.nodup_ofFn_ofInjective r.injective
  · have onto : Function.Surjective p := Finite.surjective_of_injective p.injective
    ext x
    simp only [List.mem_toFinset, List.mem_ofFn']
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨p i, rfl⟩
    · rintro ⟨i, rfl⟩
      obtain ⟨j, rfl⟩ := onto i
      exact ⟨j, rfl⟩

theorem sum_tagged_invariant (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (value : List (Fin h) → ℤ) (invariant : ∀ {xs ys}, List.Perm xs ys → value xs = value ys) :
    ((Erd23Core.taggedRoots tags word autos).map value).sum =
      (autos.length : ℤ) * ((Erd23Core.taggedRepresentatives tags word).map value).sum := by
  have valid (tag : Erd23Core.RootTag h) (mem : tag ∈ tags) :
      Erd23Core.checkRootTag A k tag = true := checked_tag_Valid A tags verified mem
  clear verified
  induction tags with
  | nil => simp [Erd23Core.taggedRoots, Erd23Core.taggedRepresentatives]
  | cons tag tail ih =>
    have ht := valid tag (List.mem_cons_self ..)
    have rest : ∀ item ∈ tail, Erd23Core.checkRootTag A k item = true :=
      fun item mem => valid item (List.mem_cons_of_mem _ mem)
    unfold Erd23Core.taggedRepresentatives Erd23Core.taggedRoots at ih ⊢
    by_cases hw : tag.1 = word
    · have hb : (tag.1 == word) = true := beq_iff_eq.mpr hw
      simp only [List.filter_cons, hb, if_true, List.map_cons, List.flatMap_cons, if_pos hw,
        List.map_append, List.sum_append, List.map_map, List.sum_cons, ih rest, mul_add]
      obtain ⟨r, _, eq⟩ := rootTag_witness A tag ht
      have constant : autos.map (value ∘ Erd23Core.reorder tag.2) =
          autos.map (fun _ => value tag.2) := by
        apply List.map_congr_left
        intro positions mem
        rw [autOK] at mem
        obtain ⟨p, _, hp⟩ := (mem_compactRootLists _ _ _).mp mem
        rw [← eq, ← hp, Function.comp_apply, reorder_embeddings]
        exact invariant (ofFn_reorder_perm r p)
      rw [constant]
      simp
    · have hb : (tag.1 == word) = false := by simpa using hw
      simp only [List.filter_cons, hb, Bool.false_eq_true, if_false, List.flatMap_cons,
        if_neg hw, List.nil_append, ih rest]

end Erdos23Enumeration
