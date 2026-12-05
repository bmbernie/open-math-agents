import FlagReplayCoreTagged
import FlagReplayCoreSieveProof
import FlagReplayCoreCachedRoots
import CompactRootOrbit

namespace Erdos23Enumeration

open Finset

theorem rootTag_witness (A : AdjMatrix h) (tag : Erd23Core.RootTag h)
    (ok : Erd23Core.checkRootTag A k tag = true) :
    ∃ e : Fin k ↪ Fin h, Matches A (matrix k tag.1) e ∧ List.ofFn e = tag.2 := by
  obtain ⟨word, vertices⟩ := tag
  simp only [Erd23Core.checkRootTag, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ok
  obtain ⟨⟨len, nd⟩, check⟩ := ok
  subst k
  let e : Fin vertices.length ↪ Fin h :=
    ⟨vertices.get, (List.nodup_iff_injective_get.mp nd)⟩
  refine ⟨e, ?_, List.ofFn_get vertices⟩
  intro i j
  have hi := List.all_eq_true.mp check i (List.mem_finRange i)
  have hj := List.all_eq_true.mp hi j (List.mem_finRange j)
  simp only [List.getElem?_eq_getElem i.isLt, List.getElem?_eq_getElem j.isLt, beq_iff_eq] at hj
  exact hj

private theorem bitmap_bit (xs : List (Fin h)) (v : Fin h) :
    (Erd23Core.rootBitmap xs).testBit v.val = decide (v ∈ xs.toFinset) := by
  change (encodeMask h (fun i => (xs.map Fin.val).contains i)).testBit v.val = _
  rw [testBit_encodeMask]
  simp only [v.isLt, decide_true, Bool.true_and]
  apply Bool.eq_iff_iff.mpr
  simp [List.mem_map, Fin.val_inj]

private theorem bitmap_eq_iff (xs ys : List (Fin h)) :
    Erd23Core.rootBitmap xs = Erd23Core.rootBitmap ys ↔ xs.toFinset = ys.toFinset := by
  constructor
  · intro hxy
    ext v
    have hbit := congrArg (fun k : ℕ => k.testBit v.val) hxy
    rw [bitmap_bit, bitmap_bit] at hbit
    simpa only [decide_eq_true_eq] using Bool.eq_iff_iff.mp hbit
  · intro hxy
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < h
    · let v : Fin h := ⟨i, hi⟩
      change (Erd23Core.rootBitmap xs).testBit v.val = (Erd23Core.rootBitmap ys).testBit v.val
      rw [bitmap_bit, bitmap_bit, hxy]
    · change (encodeMask h (fun z => (xs.map Fin.val).contains z)).testBit i =
        (encodeMask h (fun z => (ys.map Fin.val).contains z)).testBit i
      simp [testBit_encodeMask, hi]

private theorem rootList_footprint (e : Fin k ↪ Fin h) : (List.ofFn e).toFinset = rootFootprint e := by
  ext v
  simp [rootFootprint, List.mem_ofFn]

private theorem exists_tagged_footprint (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (ok : Erd23Core.checkFootprintTags A k tags = true) (e : Fin k ↪ Fin h) :
    ∃ tag ∈ tags, tag.2.toFinset = rootFootprint e := by
  simp only [Erd23Core.checkFootprintTags, Bool.and_eq_true, decide_eq_true_eq] at ok
  let R := (List.finRange h).filter (fun v => v ∈ rootFootprint e)
  have hR : R.toFinset = rootFootprint e := by ext v; simp [R]
  have perm : (List.ofFn e).Perm R := List.perm_of_nodup_nodup_toFinset_eq
    (List.nodup_ofFn.mpr e.injective) ((List.nodup_finRange _).filter _)
    (rootList_footprint e |>.trans hR.symm)
  have sz : R.length = k := by simpa using perm.length_eq.symm
  have hin : R ∈ Erd23Core.subsets k (List.finRange h) := by
    rw [← sz]
    exact sublist_mem_subsets List.filter_sublist
  have tagged := List.all_eq_true.mp ok.2 R hin
  obtain ⟨tag, ht, he⟩ := List.mem_map.mp (List.contains_iff_mem.mp tagged)
  exact ⟨tag, ht, (bitmap_eq_iff _ _).mp he |>.trans hR⟩

private theorem reorder_ofFn (r : Fin k ↪ Fin h) (ps : List (Fin k)) :
    Erd23Core.reorder (List.ofFn r) ps = ps.map r := by
  unfold Erd23Core.reorder
  induction ps with
  | nil => rfl
  | cons p tail ih => simp

theorem reorder_embeddings (r : Fin k ↪ Fin h) (p : Fin k ↪ Fin k) :
    Erd23Core.reorder (List.ofFn r) (List.ofFn p) = List.ofFn (p.trans r) := by
  rw [reorder_ofFn, List.map_ofFn]
  rfl

private noncomputable def coordinatePerm (r e : Fin k ↪ Fin h)
    (same : Set.range e = Set.range r) : Equiv.Perm (Fin k) :=
  (Equiv.ofInjective e e.injective).trans
    ((Equiv.setCongr same).trans (Equiv.ofInjective r r.injective).symm)

private theorem coordinatePerm_apply (r e : Fin k ↪ Fin h)
    (same : Set.range e = Set.range r) (i : Fin k) :
    r (coordinatePerm r e same i) = e i := by
  let iso := Equiv.ofInjective r r.injective
  let x := Equiv.setCongr same (Equiv.ofInjective e e.injective i)
  change (iso (iso.symm x)).val = e i
  rw [iso.apply_symm_apply]
  rfl

theorem checked_tag_Valid (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) {tag : Erd23Core.RootTag h}
    (mem : tag ∈ tags) : Erd23Core.checkRootTag A k tag = true := by
  simp only [Erd23Core.checkFootprintTags, Bool.and_eq_true, decide_eq_true_eq] at verified
  exact List.all_eq_true.mp verified.1.2 tag mem

private theorem checked_tags_nodup (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) :
    (tags.map fun tag => Erd23Core.rootBitmap tag.2).Nodup := by
  simp only [Erd23Core.checkFootprintTags, Bool.and_eq_true, decide_eq_true_eq] at verified
  exact verified.1.1

theorem mem_taggedRoots_iff (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (separate : ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k,
      Matches (matrix k tag.1) (matrix k word) q → tag.1 = word)
    (root : List (Fin h)) :
    root ∈ Erd23Core.taggedRoots tags word autos ↔ root ∈ compactRootLists A k (matrix k word) := by
  constructor
  · intro inTags
    obtain ⟨tag, ht, hRoot⟩ := List.mem_flatMap.mp inTags
    by_cases hw : tag.1 = word
    · simp only [hw, if_true] at hRoot
      obtain ⟨pos, posMem, result⟩ := List.mem_map.mp hRoot
      rw [autOK] at posMem
      obtain ⟨q, qm, rfl⟩ := (mem_compactRootLists (matrix k word) (matrix k word) pos).mp posMem
      obtain ⟨r, rm, repr⟩ := rootTag_witness A tag (checked_tag_Valid A tags verified ht)
      refine (mem_compactRootLists A (matrix k word) root).mpr ⟨q.trans r, ?_, ?_⟩
      · intro i j
        exact ((rm (q i) (q j)).trans (by simpa only [hw] using qm i j))
      · rwa [← repr, reorder_embeddings] at result
    · simp [hw] at hRoot
  · intro hRoot
    obtain ⟨e, em, rfl⟩ := (mem_compactRootLists A (matrix k word) root).mp hRoot
    obtain ⟨tag, ht, footprint⟩ := exists_tagged_footprint A tags verified e
    obtain ⟨r, rm, repr⟩ := rootTag_witness A tag (checked_tag_Valid A tags verified ht)
    have sameFoot : rootFootprint e = rootFootprint r := by
      rw [← rootList_footprint r, repr]
      exact footprint.symm
    let same := (rootFootprint_eq_iff _ _).mp sameFoot
    let q := coordinatePerm r e same
    have equiv (i : Fin k) : r (q i) = e i := coordinatePerm_apply r e same i
    have qm : Matches (matrix k tag.1) (matrix k word) q.toEmbedding := by
      intro i j
      change matrix k tag.1 (q i) (q j) = matrix k word i j
      rw [← rm (q i) (q j), equiv, equiv]
      exact em i j
    have hw := separate tag ht q.toEmbedding qm
    have qauto : Matches (matrix k word) (matrix k word) q.toEmbedding := by
      simpa only [hw] using qm
    have qpMem : List.ofFn q ∈ autos := by
      rw [autOK]
      exact (mem_compactRootLists (matrix k word) (matrix k word) (List.ofFn q)).mpr
        ⟨q.toEmbedding, qauto, rfl⟩
    apply List.mem_flatMap.mpr
    refine ⟨tag, ht, ?_⟩
    simp only [hw, if_true]
    apply List.mem_map.mpr
    refine ⟨_, qpMem, ?_⟩
    rw [← repr]
    change Erd23Core.reorder (List.ofFn r) (List.ofFn q.toEmbedding) = _
    rw [reorder_embeddings]
    exact congrArg List.ofFn (funext equiv)

private theorem sameFootprint_trans (q : Fin k ↪ Fin k) (r : Fin k ↪ Fin h) :
    rootFootprint (q.trans r) = rootFootprint r := by
  apply (rootFootprint_eq_iff _ _).2
  ext x
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨q i, rfl⟩
  · rintro ⟨i, rfl⟩
    have surj : Function.Surjective q := q.equivOfFiniteSelfEmbedding.surjective
    obtain ⟨j, rfl⟩ := surj i
    exact ⟨j, rfl⟩

theorem taggedRoots_nodup (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word)) :
    (Erd23Core.taggedRoots tags word autos).Nodup := by
  have autNodup : autos.Nodup := autOK ▸ compactRootLists_nodup (matrix k word) (matrix k word)
  let one (tag : Erd23Core.RootTag h) :=
    if tag.1 = word then autos.map (Erd23Core.reorder tag.2) else []
  change (tags.flatMap one).Nodup
  have bitmap_of_mem {tag} (ht : tag ∈ tags) {root : List (Fin h)} (inTag : root ∈ one tag) :
      Erd23Core.rootBitmap root = Erd23Core.rootBitmap tag.2 := by
    have valid := checked_tag_Valid A tags verified ht
    obtain ⟨r, rm, repr⟩ := rootTag_witness A tag valid
    by_cases hw : tag.1 = word
    · simp only [one, hw, if_true] at inTag
      obtain ⟨p, hp, result⟩ := List.mem_map.mp inTag
      rw [autOK] at hp
      obtain ⟨q, _, rfl⟩ := (mem_compactRootLists (matrix k word) (matrix k word) p).mp hp
      rw [← repr, reorder_embeddings] at result
      rw [← result, ← repr]
      apply (bitmap_eq_iff _ _).mpr
      simp only [rootList_footprint, sameFootprint_trans]
    · simp [one, hw] at inTag
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro tag ht
    have valid := checked_tag_Valid A tags verified ht
    obtain ⟨r, _, repr⟩ := rootTag_witness A tag valid
    by_cases hw : tag.1 = word
    · have equal : Erd23Core.reorder (List.ofFn r) = List.map r := funext (reorder_ofFn r)
      simp only [one, hw, if_true, ← repr, equal]
      exact autNodup.map (List.map_injective_iff.mpr r.injective)
    · simp [one, hw]
  · have distinct := checked_tags_nodup A tags verified
    change List.Pairwise (· ≠ ·) _ at distinct
    rw [List.pairwise_map] at distinct
    refine distinct.imp_of_mem fun hx hy neq => ?_
    apply List.disjoint_left.mpr
    intro root ha hb
    exact neq ((bitmap_of_mem hx ha).symm.trans (bitmap_of_mem hy hb))

theorem taggedRoots_perm (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (separate : ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k,
      Matches (matrix k tag.1) (matrix k word) q → tag.1 = word) :
    (Erd23Core.taggedRoots tags word autos).Perm (compactRootLists A k (matrix k word)) := by
  apply List.perm_of_nodup_nodup_toFinset_eq
  · exact taggedRoots_nodup A tags verified word autos autOK
  · exact compactRootLists_nodup A (matrix k word)
  · ext root
    simp only [List.mem_toFinset]
    exact mem_taggedRoots_iff A tags verified word autos autOK separate root

private theorem allRoots_eq (A : AdjMatrix h) (P : AdjMatrix k) :
    Erd23Core.prunedRoots A P = compactRootLists A k P := by
  rw [← degreePrunedRoots_eq]
  exact core_rootsWith A P _

theorem core_taggedPairScore_eq (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (separate : ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k,
      Matches (matrix k tag.1) (matrix k word) q → tag.1 = word)
    (data : List (ℕ × (Erd23Core.OutsideKey → ℤ))) :
    Erd23Core.pairScoreFromRoots A (Erd23Core.taggedRoots tags word autos) data =
      Erd23Core.pairScore A (Erd23Core.matrix k word) data := by
  simp only [Erd23Core.pairScore, Erd23Core.pairScoreFromRoots, core_matrix, allRoots_eq,
    weightedScore_asSum, List.map_map]
  exact ((taggedRoots_perm A tags verified word autos autOK separate).map _).sum_eq

theorem core_taggedPlainScore_eq (A : AdjMatrix h) (tags : List (Erd23Core.RootTag h))
    (verified : Erd23Core.checkFootprintTags A k tags = true) (word : ℕ)
    (autos : List (List (Fin k))) (autOK : autos = compactRootLists (matrix k word) k (matrix k word))
    (separate : ∀ tag ∈ tags, ∀ q : Fin k ↪ Fin k,
      Matches (matrix k tag.1) (matrix k word) q → tag.1 = word)
    (data : List (ℕ × (List (Fin h) → ℤ))) :
    Erd23Core.plainFromRoots (Erd23Core.taggedRoots tags word autos) k data =
      Erd23Core.plainScore A (Erd23Core.matrix k word) data := by
  simp only [Erd23Core.plainFromRoots, Erd23Core.plainScore, core_matrix, allRoots_eq]
  exact ((taggedRoots_perm A tags verified word autos autOK separate).map _).sum_eq

theorem footprintBitmap_eq_iff (xs ys : List (Fin h)) :
    Erd23Core.rootBitmap xs = Erd23Core.rootBitmap ys ↔ xs.toFinset = ys.toFinset :=
  bitmap_eq_iff xs ys

theorem ofFn_footprint (e : Fin k ↪ Fin h) : (List.ofFn e).toFinset = rootFootprint e :=
  rootList_footprint e

noncomputable def embeddingCoordinates (r e : Fin k ↪ Fin h)
    (same : Set.range e = Set.range r) : Equiv.Perm (Fin k) := coordinatePerm r e same

theorem embeddingCoordinates_apply (r e : Fin k ↪ Fin h) (same : Set.range e = Set.range r)
    (i : Fin k) : r (embeddingCoordinates r e same i) = e i := coordinatePerm_apply r e same i

theorem rootFootprint_trans_self (q : Fin k ↪ Fin k) (r : Fin k ↪ Fin h) :
    rootFootprint (q.trans r) = rootFootprint r := sameFootprint_trans q r

theorem reorder_ofFn_eq_map (r : Fin k ↪ Fin h) (ps : List (Fin k)) :
    Erd23Core.reorder (List.ofFn r) ps = ps.map r := reorder_ofFn r ps

end Erdos23Enumeration




