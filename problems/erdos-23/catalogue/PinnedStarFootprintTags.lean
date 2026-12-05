import DegreeFourStarReplay
import PinnedPrunedRootReplay
import FlagReplayCoreTaggedProof

/-! A checked footprint table supplies all root matches with a fixed center. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Erdos23Enumeration Finset

variable {h k : ℕ}

def containsStar (A : AdjMatrix h) (v : Fin h) (vertices : List (Fin h)) : Bool :=
  vertices.contains v && (List.finRange h).all (fun z => !A v z || vertices.contains z)

def checkPinnedTag (A : AdjMatrix h) (k : ℕ) (v : Fin h) (tag : Erd23Core.RootTag h) : Bool :=
  Erd23Core.checkRootTag A (k + 1) tag && (tag.2.head? == some v)

def checkPinnedFootprints (A : AdjMatrix h) (k : ℕ) (v : Fin h)
    (tags : List (Erd23Core.RootTag h)) : Bool :=
  let masks := tags.map fun tag => Erd23Core.rootBitmap tag.2
  decide masks.Nodup && (tags.all (checkPinnedTag A k v)) &&
    ((Erd23Core.subsets (k + 1) (List.finRange h)).all fun vertices =>
      !containsStar A v vertices || masks.contains (Erd23Core.rootBitmap vertices))

theorem mem_pinnedRoots {A : AdjMatrix h} {P : AdjMatrix (k + 1)} {v : Fin h}
    {root : List (Fin h)} : root ∈ pinnedCompactRootLists A P v ↔
      ∃ e : Fin (k + 1) ↪ Fin h, Matches A P e ∧ e 0 = v ∧ List.ofFn e = root := by
  rw [pinnedCompactRootLists, compactRootListsFromRestricted_eq, compactRootListsFrom_eq, List.mem_filter]
  constructor
  · rintro ⟨hr, hv⟩
    obtain ⟨e, em, rfl⟩ := (mem_compactRootLists A P _).mp hr
    refine ⟨e, em, ?_, rfl⟩
    simpa [List.ofFn_succ] using hv
  · rintro ⟨e, em, ev, rfl⟩
    exact ⟨(mem_compactRootLists A P _).mpr ⟨e, em, rfl⟩, by simp [List.ofFn_succ, ev]⟩

private theorem checkedTag {A : AdjMatrix h} {v : Fin h} {tags : List (Erd23Core.RootTag h)}
    (checked : checkPinnedFootprints A k v tags = true) {tag : Erd23Core.RootTag h}
    (ht : tag ∈ tags) : ∃ r : Fin (k + 1) ↪ Fin h,
      Matches A (matrix (k + 1) tag.1) r ∧ r 0 = v ∧ List.ofFn r = tag.2 := by
  simp only [checkPinnedFootprints, Bool.and_eq_true] at checked
  have item := List.all_eq_true.mp checked.1.2 tag ht
  simp only [checkPinnedTag, Bool.and_eq_true, beq_iff_eq] at item
  obtain ⟨r, hm, hr⟩ := rootTag_witness A tag item.1
  have head := item.2
  rw [← hr, List.ofFn_succ] at head
  exact ⟨r, hm, by simpa using head, hr⟩

private theorem coveredFootprint {A : AdjMatrix h} {P : AdjMatrix (k + 1)} {v : Fin h}
    {tags : List (Erd23Core.RootTag h)} (checked : checkPinnedFootprints A k v tags = true)
    (deg : degree A v = degree P 0) (e : Fin (k + 1) ↪ Fin h)
    (em : Matches A P e) (ev : e 0 = v) :
    ∃ tag ∈ tags, tag.2.toFinset = rootFootprint e := by
  simp only [checkPinnedFootprints, Bool.and_eq_true] at checked
  let R := (List.finRange h).filter (fun x => x ∈ rootFootprint e)
  have hR : R.toFinset = rootFootprint e := by ext x; simp [R]
  have mem (x : Fin h) : x ∈ R ↔ x ∈ rootFootprint e := by simp [R]
  have permutation : (List.ofFn e).Perm R := List.perm_of_nodup_nodup_toFinset_eq
    (List.nodup_ofFn.mpr e.injective) ((List.nodup_finRange _).filter _) ((ofFn_footprint e).trans hR.symm)
  have size : R.length = k + 1 := by simpa using permutation.length_eq.symm
  have subset : R ∈ Erd23Core.subsets (k + 1) (List.finRange h) := by
    rw [← size]
    exact sublist_mem_subsets List.filter_sublist
  have sample_eq : sample A e = P := by funext i j; exact em i j
  have sampleDegree : degree (sample A e) 0 = degree A (e 0) := by rw [sample_eq, ev, deg]
  have contains : containsStar A v R = true := by
    simp only [containsStar, Bool.and_eq_true, List.all_eq_true, List.contains_iff_mem, List.mem_finRange,
      true_implies]
    refine ⟨(mem _).2 ?_, fun x => ?_⟩
    · rw [← ev]
      exact mem_map.mpr ⟨0, mem_univ _, rfl⟩
    · cases adj : A v x with
      | false => simp
      | true =>
        obtain ⟨i, rfl⟩ := neighbor_in_full_sample A e 0 sampleDegree (ev.symm ▸ adj)
        simpa using (mem _).2 (mem_map.mpr ⟨i, mem_univ _, rfl⟩)
  have covers := List.all_eq_true.mp checked.2 R subset
  simp only [contains, Bool.not_true, Bool.false_or] at covers
  obtain ⟨tag, ht, hsame⟩ := List.mem_map.mp (List.contains_iff_mem.mp covers)
  exact ⟨tag, ht, ((footprintBitmap_eq_iff _ _).mp hsame).trans hR⟩

theorem pinnedTaggedRoots_perm (A : AdjMatrix h) (v : Fin h) (word : ℕ)
    (deg : degree A v = degree (matrix (k + 1) word) 0)
    (tags : List (Erd23Core.RootTag h)) (checked : checkPinnedFootprints A k v tags = true)
    (autos : List (List (Fin (k + 1))))
    (autos_eq : autos = pinnedCompactRootLists (matrix (k + 1) word) (matrix (k + 1) word) 0)
    (separate : ∀ tag ∈ tags, ∀ q : Fin (k + 1) ↪ Fin (k + 1), q 0 = 0 →
      Matches (matrix (k + 1) tag.1) (matrix (k + 1) word) q → tag.1 = word) :
    (Erd23Core.taggedRoots tags word autos).Perm
      (pinnedCompactRootLists A (matrix (k + 1) word) v) := by
  let P := matrix (k + 1) word
  let group (tag : Erd23Core.RootTag h) := if tag.1 = word then autos.map (Erd23Core.reorder tag.2) else []
  have autosNodup : autos.Nodup := by
    rw [autos_eq, pinnedCompactRootLists, compactRootListsFromRestricted_eq, compactRootListsFrom_eq]
    exact (compactRootLists_nodup P P).filter _
  have cover {r : List (Fin h)} : r ∈ pinnedCompactRootLists A P v → r ∈ Erd23Core.taggedRoots tags word autos := by
    intro hr
    obtain ⟨e, em, ev, rfl⟩ := mem_pinnedRoots.mp hr
    obtain ⟨tag, ht, footprint⟩ := coveredFootprint checked deg e em ev
    obtain ⟨r, rm, rv, repr⟩ := checkedTag checked ht
    have sameFoot : rootFootprint e = rootFootprint r := by rw [← ofFn_footprint r, repr, footprint]
    let same := (rootFootprint_eq_iff _ _).mp sameFoot
    let q := embeddingCoordinates r e same
    have equiv (i : Fin (k + 1)) : r (q i) = e i := embeddingCoordinates_apply r e same i
    have qzero : q 0 = 0 := r.injective ((equiv 0).trans (ev.trans rv.symm))
    have qm : Matches (matrix (k + 1) tag.1) P q.toEmbedding := by
      intro i j
      change matrix (k + 1) tag.1 (q i) (q j) = P i j
      rw [← rm (q i) (q j), equiv, equiv]
      exact em i j
    have hw := separate tag ht q.toEmbedding qzero qm
    have qa : List.ofFn q.toEmbedding ∈ autos := by
      rw [autos_eq]
      exact mem_pinnedRoots.mpr ⟨q.toEmbedding, by simpa only [hw] using qm, qzero, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨tag, ht, ?_⟩
    simp only [hw, if_true]
    apply List.mem_map.mpr
    refine ⟨_, qa, ?_⟩
    rw [← repr, reorder_embeddings]
    exact congrArg List.ofFn (funext equiv)
  have emitted {tag : Erd23Core.RootTag h} (ht : tag ∈ tags) {root : List (Fin h)}
      (hr : root ∈ group tag) : root ∈ pinnedCompactRootLists A P v ∧ root.toFinset = tag.2.toFinset := by
    by_cases hw : tag.1 = word
    · obtain ⟨pos, qp, result⟩ := List.mem_map.mp (by simpa only [group, hw, if_true] using hr)
      rw [autos_eq] at qp
      obtain ⟨q, qm, qzero, rfl⟩ := mem_pinnedRoots.mp qp
      obtain ⟨r, rm, rv, repr⟩ := checkedTag checked ht
      rw [← repr, reorder_embeddings] at result
      refine ⟨mem_pinnedRoots.mpr ⟨q.trans r, ?_, by simpa [qzero] using rv, result⟩, ?_⟩
      · intro i j
        exact (rm (q i) (q j)).trans (by simpa only [hw] using qm i j)
      · rw [← result, ← repr, ofFn_footprint, ofFn_footprint, rootFootprint_trans_self]
    · simp [group, hw] at hr
  apply List.perm_of_nodup_nodup_toFinset_eq
  · change (tags.flatMap group).Nodup
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro tag ht
      obtain ⟨r, _, _, repr⟩ := checkedTag checked ht
      by_cases hw : tag.1 = word
      · have eq : Erd23Core.reorder (List.ofFn r) = List.map r := funext (reorder_ofFn_eq_map r)
        simp only [group, hw, if_true, ← repr, eq]
        exact autosNodup.map (List.map_injective_iff.mpr r.injective)
      · simp [group, hw]
    · have pair := checked
      simp only [checkPinnedFootprints, Bool.and_eq_true, decide_eq_true_eq] at pair
      have distinct := pair.1.1
      change List.Pairwise (· ≠ ·) _ at distinct
      rw [List.pairwise_map] at distinct
      refine distinct.imp_of_mem fun hx hy neq => List.disjoint_left.mpr fun root ha hb => ?_
      exact neq ((footprintBitmap_eq_iff _ _).mpr ((emitted hx ha).2.symm.trans (emitted hy hb).2))
  · rw [pinnedCompactRootLists, compactRootListsFromRestricted_eq, compactRootListsFrom_eq]
    exact (compactRootLists_nodup A P).filter _
  · ext root
    simp only [List.mem_toFinset]
    refine ⟨fun hr => ?_, cover⟩
    obtain ⟨tag, ht, hr⟩ := List.mem_flatMap.mp hr
    exact (emitted ht hr).1

def checkLabeledPinnedModelSeparation (k : ℕ) (labeled : List (ℕ × ℕ)) : Bool :=
  labeled.all fun (a, fa) => labeled.all fun (b, fb) =>
    if a = b ∨ fa ≠ fb then true else (pinnedDegreePrunedRoots (packedMatrix (k + 1) a) b k 0).isEmpty

def checkPinnedModelSeparation (k : ℕ) (models : List ℕ) : Bool :=
  checkLabeledPinnedModelSeparation k (models.map fun w => (w, Erd23Core.patternFingerprint (matrix (k + 1) w)))

private theorem patternFingerprint_eq {a b : ℕ} (q : Fin (k + 1) ↪ Fin (k + 1))
    (matched : Matches (matrix (k + 1) a) (matrix (k + 1) b) q) :
    Erd23Core.patternFingerprint (matrix (k + 1) a) =
      Erd23Core.patternFingerprint (matrix (k + 1) b) := by
  have perm : (List.ofFn q).Perm (List.finRange (k + 1)) := by
    apply List.perm_of_nodup_nodup_toFinset_eq
    · exact List.nodup_ofFn.mpr q.injective
    · exact List.nodup_finRange _
    · ext x
      simp only [List.mem_toFinset, List.mem_ofFn, List.mem_finRange, iff_true]
      exact q.equivOfFiniteSelfEmbedding.surjective x
  exact (degreeFingerprint_perm (matrix (k + 1) a) perm).symm.trans
    (degreeFingerprint_root (matrix (k + 1) a) (matrix (k + 1) b) q matched)

theorem pinnedModel_separated {a b : ℕ} {models : List ℕ}
    (checked : checkPinnedModelSeparation k models = true) (ha : a ∈ models) (hb : b ∈ models)
    (q : Fin (k + 1) ↪ Fin (k + 1)) (qzero : q 0 = 0)
    (matched : Matches (matrix (k + 1) a) (matrix (k + 1) b) q) : a = b := by
  by_contra ne
  let label (w : ℕ) := (w, Erd23Core.patternFingerprint (matrix (k + 1) w))
  have left := List.all_eq_true.mp checked (label a) (List.mem_map_of_mem ha)
  have right := List.all_eq_true.mp left (label b) (List.mem_map_of_mem hb)
  have eq := patternFingerprint_eq q matched
  have empty : pinnedCompactRootLists (matrix (k + 1) a) (matrix (k + 1) b) 0 = [] := by
    apply List.nil_of_isEmpty
    simpa [label, ne, eq, packedMatrix_eq, pinnedDegreePrunedRoots_eq] using right
  have mem := mem_pinnedRoots.mpr ⟨q, matched, qzero, rfl⟩
  rw [empty] at mem
  exact List.not_mem_nil mem

theorem pinnedTagModels_separated {models : List ℕ} {tags : List (Erd23Core.RootTag h)}
    (checked : checkPinnedModelSeparation k models = true)
    (labels : Erd23Core.checkTagLabels models tags = true) {word : ℕ} (known : word ∈ models) :
    ∀ tag ∈ tags, ∀ q : Fin (k + 1) ↪ Fin (k + 1), q 0 = 0 →
      Matches (matrix (k + 1) tag.1) (matrix (k + 1) word) q → tag.1 = word := by
  intro tag ht q qzero matched
  have contained := List.contains_iff_mem.mp (List.all_eq_true.mp labels tag ht)
  exact pinnedModel_separated checked contained known q qzero matched

end Erdos23Catalogue.DegreeFourStarCoverage
