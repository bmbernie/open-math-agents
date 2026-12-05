import CompactBlockGroup
import Mathlib.Data.List.Sort

/-! Combine repeated one-vertex profile lists before reading the Gram matrix. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite

variable {h k : ℕ}

private def mergeCount [DecidableEq α] (key : α) : List (α × ℕ) → List (α × ℕ)
  | [] => [(key, 1)]
  | (old, count) :: tail =>
    if old = key then (old, count + 1) :: tail else (old, count) :: mergeCount key tail

private def weightedCount (value : α → ℤ) (entries : List (α × ℕ)) : ℤ :=
  (entries.map fun (x, count) => (count : ℤ) * value x).sum

private theorem weighted_mergeCount [DecidableEq α] (value : α → ℤ)
    (key : α) (state : List (α × ℕ)) :
    weightedCount value (mergeCount key state) = value key + weightedCount value state := by
  induction state with
  | nil => simp [mergeCount, weightedCount]
  | cons head tail ih =>
    obtain ⟨old, count⟩ := head
    by_cases he : old = key
    · subst old
      simp only [mergeCount, ↓reduceIte, weightedCount, List.map_cons, List.sum_cons,
        Nat.cast_add, Nat.cast_one]
      ring
    · simp only [mergeCount, he, ↓reduceIte, weightedCount, List.map_cons, List.sum_cons]
      change (count : ℤ) * value old + weightedCount value (mergeCount key tail) =
        value key + ((count : ℤ) * value old + weightedCount value tail)
      rw [ih]
      ring

/-- Evaluate each distinct key just once, with its exact multiplicity. -/
def aggregateByKey [DecidableEq α] (keys : List α) (value : α → ℤ) : ℤ :=
  weightedCount value (keys.foldl (fun state key => mergeCount key state) [])

theorem aggregateByKey_eq [DecidableEq α] (keys : List α) (value : α → ℤ) :
    aggregateByKey keys value = (keys.map value).sum := by
  have loop (keys : List α) (state : List (α × ℕ)) :
      weightedCount value (keys.foldl (fun state key => mergeCount key state) state) =
        (keys.map value).sum + weightedCount value state := by
    induction keys generalizing state with
    | nil => simp
    | cons key keys ih =>
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, weighted_mergeCount]
      ring
  simpa [aggregateByKey, weightedCount] using loop keys []

def profileScore (n h k : ℕ) (coeff : ℕ → ℕ → ℤ) (codes : List ℕ) : ℤ :=
  let diag := (codes.map fun a => coeff a a).sum
  let all := (codes.map fun a => (codes.map (coeff a)).sum).sum
  let same := momentPairFactor n h k 1 1
  let split := momentPairFactor n h k 1 2
  split * all + (same - split) * diag

private theorem profileScore_perm (n h k : ℕ) (coeff : ℕ → ℕ → ℤ)
    {codes sorted : List ℕ} (perm : codes.Perm sorted) :
    profileScore n h k coeff codes = profileScore n h k coeff sorted := by
  have diag := (perm.map fun a => coeff a a).sum_eq
  have inner (a : ℕ) : (codes.map (coeff a)).sum = (sorted.map (coeff a)).sum :=
    (perm.map (coeff a)).sum_eq
  have hall :
      (codes.map fun a => (codes.map (coeff a)).sum).sum =
        (sorted.map fun a => (sorted.map (coeff a)).sum).sum := by
    simp only [inner]
    exact (perm.map fun a => (sorted.map (coeff a)).sum).sum_eq
  simp only [profileScore, diag, hall]

private theorem split_row {W : Type} [Fintype W] [DecidableEq W]
    (profile : W → ℕ) (coeff : ℕ → ℕ → ℤ) (same split : ℤ) (x : W) :
    (∑ y, (if x = y then same else split) * (coeff (profile x) (profile y))) =
    split * (∑ y, coeff (profile x) (profile y)) + (same - split) * coeff (profile x) (profile x) := by
  have split_term (y : W) :
      (if x = y then same else split) * coeff (profile x) (profile y) =
      split * coeff (profile x) (profile y) +
        if x = y then (same - split) * coeff (profile x) (profile x) else 0 := by
    by_cases he : x = y
    · subst y
      simp only [↓reduceIte]
      ring
    · simp [he]
  simp only [split_term, sum_add_distrib, ← mul_sum, sum_ite_eq, mem_univ, ↓reduceIte]

theorem profileScore_eq (n : ℕ) (B : AdjMatrix h) (root : Fin k ↪ Fin h)
    (coeff : ℕ → ℕ → ℤ) :
    profileScore n h k coeff
      ((compactOutside (List.ofFn root)).map (compactProfileCode B (List.ofFn root))) =
      compactMomentOneTerm n B (List.ofFn root) coeff := by
  let _ := unusedFintype root
  let W := ↥(Set.range root)ᶜ
  let p := compactProfileCode B (List.ofFn root)
  let c (x : W) := p x.1
  let same := momentPairFactor n h k 1 1
  let split := momentPairFactor n h k 1 2
  have hv : profileScore n h k coeff ((compactOutside (List.ofFn root)).map p) =
      split * (∑ x : W, ∑ y : W, coeff (c x) (c y)) +
      (same - split) * (∑ x : W, coeff (c x) (c x)) := by
    simp only [profileScore, List.map_map, Function.comp_apply, sum_compactOutside]
    rfl
  rw [hv]
  have hf : compactMomentOneTerm n B (List.ofFn root) coeff =
      ∑ x : W, ∑ y : W, (if x = y then same else split) * coeff (c x) (c y) := by
    simp only [compactMomentOneTerm, List.map_map, List.length_ofFn]
    rw [sum_compactOutside]
    apply sum_congr rfl
    intro x _
    change ((compactOutside (List.ofFn root)).map fun y =>
      momentPairFactor n h k 1 (if x.val = y then 1 else 2) * coeff (c x) (p y)).sum = _
    rw [sum_compactOutside]
    apply sum_congr rfl
    intro y _
    by_cases he : x = y
    · subst y
      simp [same, c]
    · have hval : x.val ≠ y.val := fun h => he (Subtype.ext h)
      simp [he, hval, c, split]
  rw [hf]
  simp only [split_row, sum_add_distrib, ← mul_sum]

/-- Score a full one-extension block by counting profile lists. -/
def profileMomentOneBlock {word : ℕ} (n : ℕ) (B : AdjMatrix h)
    (roots : CompactRootTable B k word) (coeff : ℕ → ℕ → ℤ) : ℤ :=
  let remaining := h - (k + 2)
  let keys := roots.lists.map fun root =>
    (((compactOutside root).map (compactProfileCode B root)).insertionSort (· ≤ ·))
  (remaining.descFactorial remaining : ℤ) * aggregateByKey keys (profileScore n h k coeff)

theorem profileMomentOneBlock_eq {word : ℕ} (n : ℕ) (B : AdjMatrix h)
    (roots : CompactRootTable B k word) (coeff : ℕ → ℕ → ℤ) :
    profileMomentOneBlock n B roots coeff = compactMomentOneBlock n B roots coeff := by
  unfold profileMomentOneBlock compactMomentOneBlock
  simp only [aggregateByKey_eq, List.map_map]
  congr 1
  rw [roots.correct, sum_compactRootLists, sum_compactRootLists]
  apply sum_congr rfl
  intro root _
  simp only [Function.comp_apply]
  rw [profileScore_perm n h k coeff (List.perm_insertionSort (fun a b : ℕ => a ≤ b) _)]
  exact profileScore_eq n B root.1 coeff

/-- A checked one-extension coefficient table with profile multiplicities. -/
def EvaluatedRootGroup.profileOne {n h lo hi k : ℕ} (word : ℕ)
    (fit : k + 2 ≤ h) (rows : MomentBlockRows) (T : SparseMomentTable)
    (covers : ∀ row ∈ rows, ∀ entry ∈ row.2, entry.1 ∈ T.codes)
    (verified : T.insideOK rows (2 ^ k) = true) : EvaluatedRootGroup n h lo hi where
  group := ⟨k, word, momentBlockRows (r := 1) fit word rows⟩
  evaluate B _ :=
    let table : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    profileMomentOneBlock n B table fun a b =>
      T.coefficient (Fin.ofNat (2 ^ k) a) (Fin.ofNat (2 ^ k) b)
  correct B roots := by
    let table : CompactRootTable B k word := ⟨compactRootLists B k (matrix k word), rfl⟩
    have identify (a : Fin (2 ^ k)) : Fin.ofNat (2 ^ k) a.val = a :=
      Fin.ext (Nat.mod_eq_of_lt a.isLt)
    change profileMomentOneBlock n B table _ = _
    rw [profileMomentOneBlock_eq, compactMomentOneBlock_eq n B table roots]
    simp only [identify, T.checkInside rows covers verified]
    exact momentBlockExec_eq B roots fit (codeBound_one k) rows


end Erdos23Enumeration
