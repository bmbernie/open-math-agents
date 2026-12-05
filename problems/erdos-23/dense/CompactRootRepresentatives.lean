import CompactRootOrbit
import Mathlib.Data.List.Dedup

namespace Erdos23Enumeration

open Finset
variable {h k : ℕ}

private theorem map_filter_preimage {α β : Type*} (f : α → β) (p : β → Bool) (l : List α) :
    (l.filter (p ∘ f)).map f = (l.map f).filter p := by
  induction l with
  | nil => rfl
  | cons a l ih => by_cases h : p (f a) <;> simp [h, ih]

private def dedupByKey {α β : Type*} [BEq β] (f : α → β) (l : List α) : List α :=
  l.eraseDupsBy fun x y => f x == f y

private theorem dedupByKey_sublist {α β : Type*} [BEq β] (f : α → β) (l : List α) :
    (dedupByKey f l).Sublist l := by
  cases l with
  | nil => simp [dedupByKey]
  | cons x xs =>
    simp only [dedupByKey, List.eraseDupsBy_cons]
    exact List.Sublist.cons_cons x
      ((dedupByKey_sublist f (xs.filter fun y => (f y == f x) = false)).trans List.filter_sublist)
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

private theorem dedupByKey_map {α β : Type*} [BEq β] [LawfulBEq β]
    (f : α → β) (l : List α) : (dedupByKey f l).map f = (l.map f).eraseDups := by
  cases l with
  | nil => rfl
  | cons x xs =>
    rw [dedupByKey, List.eraseDupsBy_cons, List.map_cons, List.map_cons, List.eraseDups_cons]
    congr 1
    change (dedupByKey f (xs.filter fun y => (f y == f x) = false)).map f = _
    rw [dedupByKey_map]
    congr 1
    simpa [Function.comp_def] using map_filter_preimage f (fun y => !(y == f x)) xs
termination_by l.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

def rootBitmap (root : List (Fin h)) : ℕ :=
  encodeMask h fun i => (root.map Fin.val).contains i

private theorem rootBitmap_eq (r s : List (Fin h)) :
    rootBitmap r = rootBitmap s ↔ r.toFinset = s.toFinset := by
  have mem (xs : List (Fin h)) (i : ℕ) :
      ((xs.map Fin.val).contains i = true) ↔ ∃ v ∈ xs, v.val = i := by
    simp [List.mem_map]
  unfold rootBitmap
  constructor
  · intro he
    ext v
    have hb := congrArg (fun w : ℕ => w.testBit v.val) he
    rw [testBit_encodeMask, testBit_encodeMask] at hb
    simp only [v.isLt, decide_true, Bool.true_and] at hb
    have ht := Bool.eq_iff_iff.mp hb
    rw [mem, mem] at ht
    simp only [List.mem_toFinset]
    constructor
    · intro hv
      obtain ⟨w, hw, he⟩ := ht.mp ⟨v, hv, rfl⟩
      exact (Fin.ext he : w = v) ▸ hw
    · intro hv
      obtain ⟨w, hw, he⟩ := ht.mpr ⟨v, hv, rfl⟩
      exact (Fin.ext he : w = v) ▸ hw
  · intro hf
    apply Nat.eq_of_testBit_eq
    intro i
    rw [testBit_encodeMask, testBit_encodeMask]
    by_cases hi : i < h
    · simp only [hi, decide_true, Bool.true_and]
      apply Bool.eq_iff_iff.mpr
      rw [mem, mem]
      constructor
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, List.mem_toFinset.mp (hf ▸ List.mem_toFinset.mpr hv), rfl⟩
      · rintro ⟨v, hv, rfl⟩
        exact ⟨v, List.mem_toFinset.mp (hf.symm ▸ List.mem_toFinset.mpr hv), rfl⟩
    · simp [hi]

def compactRootRepresentatives (A : AdjMatrix h) (P : AdjMatrix k) : List (List (Fin h)) :=
  dedupByKey rootBitmap (compactRootLists A k P)

theorem compactRep_sublist (A : AdjMatrix h) (P : AdjMatrix k) :
    (compactRootRepresentatives A P).Sublist (compactRootLists A k P) :=
  dedupByKey_sublist rootBitmap _

private theorem eraseDups_nodup {α : Type*} [BEq α] [LawfulBEq α]
    (xs : List α) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons, List.nodup_cons]
    refine ⟨?_, eraseDups_nodup (xs.filter fun y => !(y == x))⟩
    rw [List.mem_eraseDups]
    simp
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)
theorem compactRep_nodup_keys (A : AdjMatrix h) (P : AdjMatrix k) :
    ((compactRootRepresentatives A P).map rootBitmap).Nodup := by
  rw [compactRootRepresentatives, dedupByKey_map]
  exact eraseDups_nodup _

theorem compactRep_cover (A : AdjMatrix h) (P : AdjMatrix k) (r : List (Fin h))
    (hr : r ∈ compactRootLists A k P) :
    ∃ s ∈ compactRootRepresentatives A P, s.toFinset = r.toFinset := by
  have hm : rootBitmap r ∈ (compactRootRepresentatives A P).map rootBitmap := by
    rw [compactRootRepresentatives, dedupByKey_map, List.mem_eraseDups]
    exact List.mem_map_of_mem hr
  obtain ⟨s, hs, hr⟩ := List.mem_map.mp hm
  exact ⟨s, hs, (rootBitmap_eq s r).mp hr⟩

private theorem listKey_injOn {α β : Type*} (key : α → β) (l : List α)
    (hn : (l.map key).Nodup) : ∀ x ∈ l, ∀ y ∈ l, key x = key y → x = y := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.nodup_cons] at hn
    intro x hx y hy he
    rcases List.mem_cons.mp hx with rfl | hxt
    · rcases List.mem_cons.mp hy with rfl | hyt
      · rfl
      · have hmem : key y ∈ l.map key := List.mem_map_of_mem hyt
        exact (hn.1 (he.symm ▸ hmem)).elim
    · rcases List.mem_cons.mp hy with rfl | hyt
      · have hmem : key x ∈ l.map key := List.mem_map_of_mem hxt
        exact (hn.1 (he ▸ hmem)).elim
      · exact ih hn.2 x hxt y hyt he

private theorem toFinset_rootList (e : Fin k ↪ Fin h) : (List.ofFn e).toFinset = rootFootprint e := by
  ext x
  simp [rootFootprint, List.mem_ofFn, Finset.mem_map]

noncomputable def representativeFinset (A : AdjMatrix h) (P : AdjMatrix k) :
    Finset (MatchingRoot A P) :=
  univ.filter fun e => List.ofFn e.1 ∈ compactRootRepresentatives A P

theorem representativeFinset_unique (A : AdjMatrix h) (P : AdjMatrix k) :
    Set.InjOn (fun e : MatchingRoot A P => rootFootprint e.1) (representativeFinset A P : Set _) := by
  intro x hx y hy he
  have hx' : List.ofFn x.1 ∈ compactRootRepresentatives A P := by
    simpa [representativeFinset] using hx
  have hy' : List.ofFn y.1 ∈ compactRootRepresentatives A P := by
    simpa [representativeFinset] using hy
  have keyEq : rootBitmap (List.ofFn x.1) = rootBitmap (List.ofFn y.1) :=
    (rootBitmap_eq _ _).mpr (by simpa only [toFinset_rootList] using he)
  have h := listKey_injOn rootBitmap _ (compactRep_nodup_keys A P) _ hx' _ hy' keyEq
  exact (rootListEmbedding A P).injective h

theorem representativeFinset_complete (A : AdjMatrix h) (P : AdjMatrix k) (e : MatchingRoot A P) :
    ∃ f ∈ representativeFinset A P, rootFootprint f.1 = rootFootprint e.1 := by
  have hm := (mem_compactRootLists A P (List.ofFn e.1)).mpr ⟨e.1, e.2, rfl⟩
  obtain ⟨l, hl, he⟩ := compactRep_cover A P (List.ofFn e.1) hm
  obtain ⟨f, hf, rfl⟩ := (mem_compactRootLists A P l).mp
    ((compactRep_sublist A P).subset hl)
  exact ⟨⟨f, hf⟩, by simpa [representativeFinset] using hl,
    by simpa only [toFinset_rootList] using he⟩

theorem sum_compactRepresentatives (A : AdjMatrix h) (P : AdjMatrix k) (f : List (Fin h) → ℤ) :
    ((compactRootRepresentatives A P).map f).sum =
      (representativeFinset A P).sum (fun e => f (List.ofFn e.1)) := by
  let R : Finset (List (Fin h)) := ⟨compactRootRepresentatives A P,
    (compactRootLists_nodup A P).sublist (compactRep_sublist A P)⟩
  have hR : (representativeFinset A P).map (rootListEmbedding A P) = R := by
    ext l
    rw [Finset.mem_map]
    change (∃ e ∈ representativeFinset A P, List.ofFn e.1 = l) ↔ l ∈ compactRootRepresentatives A P
    constructor
    · rintro ⟨e, he, rfl⟩
      simpa [representativeFinset] using he
    · intro hl
      obtain ⟨e, hm, rfl⟩ := (mem_compactRootLists A P l).mp ((compactRep_sublist A P).subset hl)
      exact ⟨⟨e, hm⟩, by simpa [representativeFinset] using hl, rfl⟩
  change R.sum f = _
  rw [← hR, Finset.sum_map]
  rfl

end Erdos23Enumeration


