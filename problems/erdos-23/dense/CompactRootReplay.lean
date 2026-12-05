import FlagReplayCore
import RootedEmbedding
import Mathlib.Data.List.OfFn

/-! Enumerate matching root events using plain vertex lists. -/

namespace Erdos23Enumeration

variable {h k : ℕ}

private def tailPattern (P : AdjMatrix (k + 1)) : AdjMatrix k :=
  fun i j => P i.succ j.succ

private def pairMatches (ok : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a :: as, b :: bs => ok a b && pairMatches ok as bs
  | _, _ => false

private theorem pairMatches_ofFn (ok : α → β → Bool) (a : Fin k → α) (b : Fin k → β) :
    pairMatches ok (List.ofFn a) (List.ofFn b) = true ↔ ∀ i, ok (a i) (b i) = true := by
  induction k with
  | zero => simp [pairMatches]
  | succ k ih => simp [List.ofFn_succ, pairMatches, ih, Fin.forall_fin_succ]

private def allowedHead (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tail : List (Fin h)) (x : Fin h) : Bool :=
  !tail.contains x && (A x x == P 0 0) &&
    pairMatches (fun y bits => (A x y == bits.1) && (A y x == bits.2)) tail
      (List.ofFn (fun i : Fin k => (P 0 i.succ, P i.succ 0)))

/-- The lists of vertices of embeddings with the prescribed pattern. -/
def compactRootLists (A : AdjMatrix h) : (k : ℕ) → AdjMatrix k → List (List (Fin h))
  | 0, _ => [[]]
  | k + 1, P => (compactRootLists A k (tailPattern P)).flatMap fun tail =>
    ((List.finRange h).filter (allowedHead A P tail)).map fun x => x :: tail

/-- Enumerate matching root lists with the first vertex prescribed. -/
def compactRootListsFrom (A : AdjMatrix h) (P : AdjMatrix (k + 1)) (pivot : Fin h) :
    List (List (Fin h)) :=
  ((compactRootLists A k (tailPattern P)).filter (fun tail => allowedHead A P tail pivot)).map
    (pivot :: ·)

theorem compactRootListsFrom_eq (A : AdjMatrix h) (P : AdjMatrix (k + 1)) (pivot : Fin h) :
    compactRootListsFrom A P pivot =
      (compactRootLists A (k + 1) P).filter (fun root => root.head? == some pivot) := by
  rw [compactRootLists, List.filter_flatMap]
  unfold compactRootListsFrom
  induction compactRootLists A k (tailPattern P) with
  | nil => rfl
  | cons tail tails ih =>
    have step :
        (((List.finRange h).filter (allowedHead A P tail)).map fun x => x :: tail).filter
            (fun root => root.head? == some pivot) =
          if allowedHead A P tail pivot then [pivot :: tail] else [] := by
      rw [List.filter_map, List.filter_filter]
      change (((List.finRange h).filter
        (fun x => (x == pivot) && allowedHead A P tail x)).map fun x => x :: tail) = _
      by_cases ha : allowedHead A P tail pivot = true
      · have heq : ((List.finRange h).filter
            (fun x => (x == pivot) && allowedHead A P tail x)) = [pivot] := by
          have hn := (List.nodup_finRange h).filter
            (fun x => (x == pivot) && allowedHead A P tail x)
          apply List.Perm.eq_singleton
          apply (List.perm_ext_iff_of_nodup hn (by simp)).2
          intro x
          by_cases hx : x = pivot <;> simp [hx, ha]
        simp [ha, heq]
      · have heq : ((List.finRange h).filter
            (fun x => (x == pivot) && allowedHead A P tail x)) = [] := by
          apply List.filter_eq_nil_iff.2
          intro x _
          by_cases hx : x = pivot <;> simp [hx, ha]
        simp [ha, heq]
    cases ht : allowedHead A P tail pivot <;> simp [ht, step, ih]

private theorem allowedHead_iff (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (e : Fin k ↪ Fin h) (x : Fin h) :
    allowedHead A P (List.ofFn e) x = true ↔
      x ∉ Set.range e ∧ A x x = P 0 0 ∧
        ∀ i, A x (e i) = P 0 i.succ ∧ A (e i) x = P i.succ 0 := by
  simp [allowedHead, List.mem_ofFn', pairMatches_ofFn, and_assoc]

private def tailEmbedding (e : Fin (k + 1) ↪ Fin h) : Fin k ↪ Fin h :=
  ⟨fun i => e i.succ, fun _ _ he => Fin.succ_injective _ (e.injective he)⟩

private def consEmbedding (x : Fin h) (tail : Fin k ↪ Fin h)
    (fresh : x ∉ Set.range tail) : Fin (k + 1) ↪ Fin h where
  toFun := Fin.cons x tail
  inj' := by
    intro i j
    refine Fin.cases ?_ (fun i => ?_) i
    · refine Fin.cases (fun _ => rfl) (fun j h => ?_) j
      exact (fresh ⟨j, h.symm⟩).elim
    · refine Fin.cases (fun h => ?_) (fun j h => ?_) j
      · exact (fresh ⟨i, h⟩).elim
      · exact congrArg Fin.succ (tail.injective h)

theorem mem_compactRootLists (A : AdjMatrix h) (P : AdjMatrix k) (root : List (Fin h)) :
    root ∈ compactRootLists A k P ↔
      ∃ e : Fin k ↪ Fin h, Matches A P e ∧ List.ofFn e = root := by
  induction k generalizing root with
  | zero =>
    simp only [compactRootLists, List.mem_singleton]
    constructor
    · intro hr
      exact ⟨Function.Embedding.ofIsEmpty, fun i => Fin.elim0 i, hr.symm⟩
    · rintro ⟨e, _, he⟩
      simpa using he.symm
  | succ k ih =>
    simp only [compactRootLists, List.mem_flatMap, List.mem_map, List.mem_filter,
      List.mem_finRange, true_and]
    constructor
    · rintro ⟨xs, hxs, x, hx, rfl⟩
      obtain ⟨tail, htail, rfl⟩ := (ih (tailPattern P) xs).1 hxs
      obtain ⟨fresh, hdiag, hhead⟩ := (allowedHead_iff A P tail x).1 hx
      refine ⟨consEmbedding x tail fresh, ?_, ?_⟩
      · intro i j
        exact Fin.cases (Fin.cases hdiag (fun j => (hhead j).1) j)
          (fun i => Fin.cases ((hhead i).2) (htail i) j) i
      · rw [List.ofFn_succ]
        rfl
    · rintro ⟨e, he, rfl⟩
      let tail := tailEmbedding e
      have htail : Matches A (tailPattern P) tail := fun i j => he i.succ j.succ
      have hfresh : e 0 ∉ Set.range tail := by
        rintro ⟨i, hi⟩
        exact Fin.succ_ne_zero i (e.injective hi)
      refine ⟨List.ofFn tail, (ih (tailPattern P) _).2 ⟨tail, htail, rfl⟩, e 0,
        (allowedHead_iff A P tail (e 0)).2 ⟨hfresh, he 0 0, fun i => ⟨he 0 i.succ, he i.succ 0⟩⟩, ?_⟩
      rw [List.ofFn_succ]
      rfl

theorem compactRootLists_nodup (A : AdjMatrix h) (P : AdjMatrix k) :
    (compactRootLists A k P).Nodup := by
  induction k with
  | zero => simp [compactRootLists]
  | succ k ih =>
    rw [compactRootLists, List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro tail _
      exact List.Nodup.map (fun _ _ he => (List.cons.inj he).1)
        ((List.nodup_finRange h).filter _)
    · apply (ih (tailPattern P)).imp
      intro l r hne
      apply List.disjoint_left.mpr
      intro x hx hy
      obtain ⟨a, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨b, _, h⟩ := List.mem_map.mp hy
      exact hne (List.cons.inj h).2.symm

private def rootPositionsFit : (k : ℕ) → (Fin k → Fin h → Bool) → List (Fin h) → Bool
  | 0, _, [] => true
  | k + 1, allow, x :: tail =>
    allow 0 x && rootPositionsFit k (fun i => allow i.succ) tail
  | _, _, _ => false

private theorem rootPositionsFit_ofFn (allow : Fin k → Fin h → Bool) (e : Fin k → Fin h) :
    rootPositionsFit k allow (List.ofFn e) = true ↔ ∀ i, allow i (e i) = true := by
  induction k with
  | zero => simp [rootPositionsFit]
  | succ k ih => simp [List.ofFn_succ, rootPositionsFit, ih, Fin.forall_fin_succ]

private def compactRootListsRestricted (A : AdjMatrix h) :
    (k : ℕ) → AdjMatrix k → (Fin k → Fin h → Bool) → List (List (Fin h))
  | 0, _, _ => [[]]
  | k + 1, P, allow =>
    let candidates := (List.finRange h).filter (allow 0)
    (compactRootListsRestricted A k (tailPattern P) (fun i => allow i.succ)).flatMap
      fun tail => (candidates.filter (allowedHead A P tail)).map (· :: tail)

private theorem compactRootListsRestricted_eq (A : AdjMatrix h) (P : AdjMatrix k)
    (allow : Fin k → Fin h → Bool) :
    compactRootListsRestricted A k P allow =
      (compactRootLists A k P).filter (rootPositionsFit k allow) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [compactRootListsRestricted, ih, compactRootLists, List.filter_flatMap]
    simp only [List.filter_filter]
    have headEq (tail : List (Fin h)) :
        (((List.finRange h).filter (allowedHead A P tail)).map (· :: tail)).filter
          (rootPositionsFit (k + 1) allow) =
        if rootPositionsFit k (fun i => allow i.succ) tail then
          ((List.finRange h).filter (fun x => allowedHead A P tail x && allow 0 x)).map
            (· :: tail)
        else [] := by
      rw [List.filter_map, List.filter_filter]
      cases ht : rootPositionsFit k (fun i => allow i.succ) tail <;>
        simp [rootPositionsFit, ht, Bool.and_comm]
    generalize compactRootLists A k (tailPattern P) = tails
    induction tails with
    | nil => rfl
    | cons tail tails ih =>
      rw [List.flatMap_cons, headEq]
      cases ht : rootPositionsFit k (fun i => allow i.succ) tail <;>
        simp only [List.filter_cons, ht, Bool.false_eq_true, if_false, if_true,
          List.flatMap_cons, List.nil_append, ih]

/-- Enumerate only root lists satisfying the position restrictions. -/
def compactRootListsWith (A : AdjMatrix h) (P : AdjMatrix k)
    (allow : Fin k → Fin h → Bool) : List (List (Fin h)) :=
  compactRootListsRestricted A k P allow

theorem compactRootListsWith_eq (A : AdjMatrix h) (P : AdjMatrix k)
    (allow : Fin k → Fin h → Bool)
    (all : ∀ e : Fin k ↪ Fin h, Matches A P e → ∀ i, allow i (e i) = true) :
    compactRootListsWith A P allow = compactRootLists A k P := by
  rw [compactRootListsWith, compactRootListsRestricted_eq]
  apply List.filter_eq_self.mpr
  intro root mem
  obtain ⟨e, matchRoot, rfl⟩ := (mem_compactRootLists A P root).mp mem
  exact (rootPositionsFit_ofFn allow e).mpr (all e matchRoot)

private def pinnedSuffixAllows (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (pivot : Fin h) (i : Fin k) (x : Fin h) : Bool :=
  (x != pivot) && (A pivot x == P 0 i.succ) && (A x pivot == P i.succ 0)

/-- Match suffix vertices against the pivot as each vertex is selected. -/
def compactRootListsFromRestricted (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (pivot : Fin h) : List (List (Fin h)) :=
  if A pivot pivot == P 0 0 then
    (compactRootListsRestricted A k (tailPattern P) (pinnedSuffixAllows A P pivot)).map
      (pivot :: ·)
  else []

theorem compactRootListsFromRestricted_eq (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (pivot : Fin h) : compactRootListsFromRestricted A P pivot = compactRootListsFrom A P pivot := by
  have test (tail : List (Fin h)) (ht : tail ∈ compactRootLists A k (tailPattern P)) :
      allowedHead A P tail pivot =
        ((A pivot pivot == P 0 0) && rootPositionsFit k (pinnedSuffixAllows A P pivot) tail) := by
    obtain ⟨e, _, rfl⟩ := (mem_compactRootLists A (tailPattern P) tail).1 ht
    apply Bool.eq_iff_iff.mpr
    rw [Bool.and_eq_true, rootPositionsFit_ofFn, allowedHead_iff, beq_iff_eq]
    simp only [pinnedSuffixAllows, Bool.and_eq_true, beq_iff_eq, bne_iff_ne]
    constructor
    · rintro ⟨fresh, diagonal, both⟩
      exact ⟨diagonal, fun i => ⟨⟨fun he => fresh ⟨i, he⟩, (both i).1⟩, (both i).2⟩⟩
    · rintro ⟨diagonal, both⟩
      exact ⟨fun ⟨i, hi⟩ => (both i).1.1 hi, diagonal, fun i => ⟨(both i).1.2, (both i).2⟩⟩
  unfold compactRootListsFromRestricted compactRootListsFrom
  rw [compactRootListsRestricted_eq, List.filter_congr (fun tail ht => test tail ht)]
  cases A pivot pivot == P 0 0 <;> simp

/-- Executable finite set produced by the list enumeration. -/
def compactRootFinset (A : AdjMatrix h) (P : AdjMatrix k) : Finset (List (Fin h)) :=
  ⟨compactRootLists A k P, compactRootLists_nodup A P⟩

def rootListEmbedding (A : AdjMatrix h) (P : AdjMatrix k) :
    {e : Fin k ↪ Fin h // Matches A P e} ↪ List (Fin h) :=
  ⟨fun e => List.ofFn e.1, fun _ _ eq => Subtype.ext (DFunLike.coe_injective (List.ofFn_injective eq))⟩

theorem compactRootFinset_eq (A : AdjMatrix h) (P : AdjMatrix k) :
    compactRootFinset A P =
      (@Finset.univ _ (matchingFintype A k P)).map (rootListEmbedding A P) := by
  ext root
  change root ∈ compactRootLists A k P ↔ _
  rw [mem_compactRootLists, Finset.mem_map]
  constructor
  · rintro ⟨e, hm, he⟩
    exact ⟨⟨e, hm⟩, @Finset.mem_univ _ (matchingFintype A k P) ⟨e, hm⟩, he⟩
  · rintro ⟨e, _, he⟩
    exact ⟨e.1, e.2, he⟩

theorem sum_compactRootLists (A : AdjMatrix h) (P : AdjMatrix k) (f : List (Fin h) → ℤ) :
    ((compactRootLists A k P).map f).sum =
      (@Finset.univ _ (matchingFintype A k P)).sum (fun e => f (List.ofFn e.1)) := by
  change (compactRootFinset A P).sum f = _
  rw [compactRootFinset_eq, Finset.sum_map]
  rfl

/-- The unused vertices, in increasing label order. -/
def compactOutside (root : List (Fin h)) : List (Fin h) :=
  (List.finRange h).filter fun x => !root.contains x

theorem compactOutside_nodup (root : List (Fin h)) : (compactOutside root).Nodup :=
  (List.nodup_finRange h).filter _

theorem compactOutside_eq (e : Fin k ↪ Fin h) :
    (⟨compactOutside (List.ofFn e), compactOutside_nodup _⟩ : Finset (Fin h)) = unusedVertices e := by
  ext x
  rw [mem_unusedVertices]
  change x ∈ compactOutside (List.ofFn e) ↔ _
  simp [compactOutside, List.mem_ofFn']

theorem sum_compactOutside (e : Fin k ↪ Fin h) (f : Fin h → ℤ) :
    ((compactOutside (List.ofFn e)).map f).sum =
      (@Finset.univ _ (unusedFintype e)).sum (fun x => f x.1) := by
  change ((⟨compactOutside (List.ofFn e), compactOutside_nodup _⟩ : Finset (Fin h)).sum f) = _
  rw [compactOutside_eq]
  have hs : (@Finset.univ _ (unusedFintype e)).map (Function.Embedding.subtype _) =
      unusedVertices e := by
    ext x
    rw [Finset.mem_map, mem_unusedVertices]
    constructor
    · rintro ⟨y, _, rfl⟩
      exact y.2
    · intro hx
      exact ⟨⟨x, hx⟩, @Finset.mem_univ _ (unusedFintype e) ⟨x, hx⟩, rfl⟩
  rw [← hs, Finset.sum_map]
  rfl

private theorem compactRoot_length (A : AdjMatrix h) (P : AdjMatrix k)
    (r : List (Fin h)) (hr : r ∈ compactRootLists A k P) : r.length = k := by
  obtain ⟨e, _, rfl⟩ := (mem_compactRootLists A P r).1 hr
  simp

private def toRootEmbedding (A : AdjMatrix h) (P : AdjMatrix k)
    (r : {l // l ∈ compactRootLists A k P}) : {e : Fin k ↪ Fin h // Matches A P e} := by
  let f : Fin k → Fin h := fun i => r.1[i.val]'(by rw [compactRoot_length A P r.1 r.2]; exact i.isLt)
  have equation : ∀ (e : Fin k ↪ Fin h), List.ofFn e = r.1 → ∀ i, f i = e i := by
    intro e he i
    exact Option.some.inj ((List.getElem?_eq_getElem (by rw [compactRoot_length A P r.1 r.2]; exact i.isLt)).symm.trans
      (by rw [← he, List.getElem?_ofFn, dif_pos i.isLt]))
  refine ⟨⟨f, ?_⟩, ?_⟩
  · intro i j hij
    obtain ⟨e, _, he⟩ := (mem_compactRootLists A P r.1).1 r.2
    exact e.injective ((equation e he i).symm.trans (hij.trans (equation e he j)))
  · intro i j
    obtain ⟨e, hm, he⟩ := (mem_compactRootLists A P r.1).1 r.2
    change A (f i) (f j) = P i j
    rw [equation e he i, equation e he j]
    exact hm i j

private def compactRootEquiv (A : AdjMatrix h) (P : AdjMatrix k) :
    {l // l ∈ compactRootLists A k P} ≃ {e : Fin k ↪ Fin h // Matches A P e} where
  toFun := toRootEmbedding A P
  invFun e := ⟨List.ofFn e.1, (mem_compactRootLists A P _).2 ⟨e.1, e.2, rfl⟩⟩
  left_inv r := by
    apply Subtype.ext
    change List.ofFn (toRootEmbedding A P r).1 = r.1
    apply List.ext_getElem
    · simp [compactRoot_length A P r.1 r.2]
    · intro i hi hj
      simp only [List.getElem_ofFn]
      rfl
  right_inv e := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    change (List.ofFn e.1)[i.val]'_ = e.1 i
    simp

/-- A root list that can be shared by every extension of one tail pattern. -/
structure CompactRootTable (A : AdjMatrix h) (k word : ℕ) where
  lists : List (List (Fin h))
  correct : lists = compactRootLists A k (matrix k word)

def CompactRootTable.empty (A : AdjMatrix h) (word : ℕ) : CompactRootTable A 0 word :=
  ⟨[[]], rfl⟩

def CompactRootTable.extend {A : AdjMatrix h} {word tailWord : ℕ}
    (tails : CompactRootTable A k tailWord)
    (compatible : ∀ i j : Fin k, adj tailWord i.val j.val = adj word i.succ.val j.succ.val) :
    CompactRootTable A (k + 1) word where
  lists := tails.lists.flatMap fun tail =>
    ((List.finRange h).filter (allowedHead A (matrix (k + 1) word) tail)).map (· :: tail)
  correct := by
    rw [tails.correct, compactRootLists]
    have he : matrix k tailWord = tailPattern (matrix (k + 1) word) := funext fun i =>
      funext fun j => compatible i j
    rw [he]

@[instance_reducible]
def CompactRootTable.source {A : AdjMatrix h} {word : ℕ} (table : CompactRootTable A k word) :
    RootSource A k word :=
  let lists : Finset (List (Fin h)) := ⟨table.lists, by
    change table.lists.Nodup
    rw [table.correct]
    exact compactRootLists_nodup A _⟩
  letI : Fintype {l // l ∈ compactRootLists A k (matrix k word)} :=
    Fintype.subtype lists (fun _ => by change _ ∈ table.lists ↔ _; rw [table.correct])
  Fintype.ofEquiv _ (compactRootEquiv A (matrix k word))

/-- Drop-in replacement for the general rooted finite type, with lightweight
list recursion to enumerate its vertices. -/
@[instance_reducible]
def compactRootSource (A : AdjMatrix h) (k word : ℕ) : RootSource A k word :=
  (⟨compactRootLists A k (matrix k word), rfl⟩ : CompactRootTable A k word).source

theorem core_pairMatches (ok : α → β → Bool) (a : List α) (b : List β) :
    Erd23Core.pairMatches ok a b = pairMatches ok a b := by
  induction a generalizing b with
  | nil => cases b <;> rfl
  | cons v rest ih =>
    cases b with
    | nil => rfl
    | cons w ws => simp only [Erd23Core.pairMatches, pairMatches, ih]

theorem core_allowedHead (A : AdjMatrix h) (P : AdjMatrix (k + 1))
    (tail : List (Fin h)) (x : Fin h) :
    Erd23Core.allowedHead A P tail x = allowedHead A P tail x := by
  simp only [Erd23Core.allowedHead, allowedHead, core_pairMatches]

theorem core_rootsWith (A : AdjMatrix h) (P : AdjMatrix k) (allow : Fin k → Fin h → Bool) :
    Erd23Core.rootsWith A k P allow = compactRootListsWith A P allow := by
  unfold compactRootListsWith
  induction k with
  | zero => rfl
  | succ k ih =>
    have head (xs : List (Fin h)) : Erd23Core.allowedHead A P xs = allowedHead A P xs :=
      funext (core_allowedHead A P xs)
    simp only [Erd23Core.rootsWith, compactRootListsRestricted, head]
    rw [show Erd23Core.tail P = tailPattern P from rfl, ih]

/-- The core-only evaluator enumerates the same pivot-restricted root lists. -/
theorem core_pinnedRoots (A : AdjMatrix h) (P : AdjMatrix (k + 1)) (pivot : Fin h) :
    Erd23Core.pinnedRoots A P pivot = compactRootListsFromRestricted A P pivot := by
  have h : Erd23Core.rootsWith A k (Erd23Core.tail P) (pinnedSuffixAllows A P pivot) =
      compactRootListsRestricted A k (tailPattern P) (pinnedSuffixAllows A P pivot) :=
    core_rootsWith A (tailPattern P) (pinnedSuffixAllows A P pivot)
  unfold Erd23Core.pinnedRoots compactRootListsFromRestricted
  change (if A pivot pivot == P 0 0 then
    (Erd23Core.rootsWith A k (Erd23Core.tail P) (pinnedSuffixAllows A P pivot)).map
      (pivot :: ·) else []) = _
  rw [h]

/-- The pinned root search can reject candidates by additional tests on
their position in the suffix, such as bounds on their degree. -/
def pinnedRootsWith (A : AdjMatrix h) (P : AdjMatrix (k + 1)) (pivot : Fin h)
    (allow : Fin k → Fin h → Bool) : List (List (Fin h)) :=
  if A pivot pivot == P 0 0 then
    (Erd23Core.rootsWith A k (Erd23Core.tail P)
      (fun i x => pinnedSuffixAllows A P pivot i x && allow i x)).map (pivot :: ·)
  else []

theorem pinnedRootsWith_eq (A : AdjMatrix h) (P : AdjMatrix (k + 1)) (pivot : Fin h)
    (allow : Fin k → Fin h → Bool)
    (all : ∀ e : Fin (k + 1) ↪ Fin h, Matches A P e → e 0 = pivot → ∀ i, allow i (e i.succ) = true) :
    pinnedRootsWith A P pivot allow = compactRootListsFromRestricted A P pivot := by
  by_cases hd : (A pivot pivot == P 0 0) = true
  · simp only [pinnedRootsWith, compactRootListsFromRestricted, hd, if_true, core_rootsWith,
      compactRootListsWith, compactRootListsRestricted_eq]
    apply congrArg (List.map (pivot :: ·))
    apply List.filter_congr
    intro tail ht
    obtain ⟨r, hr, rfl⟩ := (mem_compactRootLists A (tailPattern P) tail).mp ht
    apply Bool.eq_iff_iff.mpr
    simp only [rootPositionsFit_ofFn, Bool.and_eq_true]
    refine ⟨fun h i => (h i).1, fun h i => ⟨h i, ?_⟩⟩
    have hroot : pivot :: List.ofFn r ∈ compactRootListsFromRestricted A P pivot := by
      simp only [compactRootListsFromRestricted, hd, if_true, compactRootListsRestricted_eq]
      apply List.mem_map.mpr
      refine ⟨List.ofFn r, List.mem_filter.mpr ⟨ht, (rootPositionsFit_ofFn _ r).mpr h⟩, rfl⟩
    rw [compactRootListsFromRestricted_eq, compactRootListsFrom_eq] at hroot
    obtain ⟨e, he, repr⟩ := (mem_compactRootLists A P _).mp (List.mem_filter.mp hroot).1
    rw [List.ofFn_succ] at repr
    have head : e 0 = pivot := (List.cons.inj repr).1
    have tail_eq := List.ofFn_injective (List.cons.inj repr).2
    change allow i (r i) = true
    rw [← congrFun tail_eq i]
    exact all e he head i
  · simp [pinnedRootsWith, compactRootListsFromRestricted, hd]

end Erdos23Enumeration



