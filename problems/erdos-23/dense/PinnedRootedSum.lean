import PinnedGraphRows
import RootedEmbedding

/-! Split pinned samples into matching rooted events and two outer positions. -/

namespace Erdos23Enumeration

open Finset Erdos23Finite
open scoped BigOperators

def pinnedRootedSumSamples {n k : ℕ} (A : AdjMatrix n) (P : AdjMatrix (k + 1))
    (pivot : Fin n) (f : AdjMatrix (k + 3) → ℤ) : ℤ :=
  (@univ _ (matchingFintype A (k+1) P)).sum fun root =>
    if root.1 0 = pivot then rootedSampleTerm (r := 2) A root.1 f else 0

theorem pinnedRootedSumSamples_eq {n k : ℕ} (A : AdjMatrix n) (P : AdjMatrix (k + 1))
    (pivot : Fin n) (f : AdjMatrix (k + 3) → ℤ)
    (zero : ∀ B, ¬ Matches B P (Fin.castAddEmb 2) → f B = 0) :
    pinnedRootedSumSamples A P pivot f = pinnedSampleSum pivot (fun e => f (sample A e)) := by
  classical
  let inner (e : Fin (k+1) ↪ Fin n) (a : Fin 2 ↪ ↥(Set.range e)ᶜ) :=
    f (sample A ((executableSplit (k+1) 2 (Fin n)).symm ⟨e, a⟩))
  let canonical (e : Fin (k+1) ↪ Fin n) : Fintype (Fin 2 ↪ ↥(Set.range e)ᶜ) := inferInstance
  let term (e : Fin (k+1) ↪ Fin n) := if e 0 = pivot then ∑ a, inner e a else 0
  have leftSum : pinnedRootedSumSamples A P pivot f =
      (@univ _ (matchingFintype A (k+1) P)).sum (fun e => term e.1) := by
    unfold pinnedRootedSumSamples rootedSampleTerm
    apply sum_congr rfl
    intro root _
    by_cases hr : root.1 0 = pivot
    · simp only [term, hr, if_true]
      let computed := @sampleFintype ↥(Set.range root.1)ᶜ (unusedFintype root.1) inferInstance 2
      exact congrArg (fun inst => (@univ _ inst).sum (inner root.1))
        (Subsingleton.elim computed (canonical root.1))
    · simp [term, hr]
  have rightSum : pinnedSampleSum pivot (fun e : Fin (k+3) ↪ Fin n => f (sample A e)) = ∑ e, term e := by
    let gate (p : Σ e : Fin (k+1) ↪ Fin n, Fin 2 ↪ ↥(Set.range e)ᶜ) :=
      if p.1 0 = pivot then inner p.1 p.2 else 0
    calc
      _ = ∑ e : Fin (k+3) ↪ Fin n, gate (executableSplit (k+1) 2 (Fin n) e) := by
        unfold pinnedSampleSum
        apply sum_congr rfl
        intro e _
        have hprefix : ((executableSplit (k+1) 2 (Fin n) e).1) 0 = e 0 := rfl
        let split := executableSplit (k+1) 2 (Fin n)
        have same : split.symm ⟨(split e).1, (split e).2⟩ = e := split.symm_apply_apply e
        simp only [gate, inner, hprefix]
        rw [show _ = _ from same]
      _ = ∑ p, gate p := (executableSplit (k+1) 2 (Fin n)).sum_comp gate
      _ = _ := by
        rw [Fintype.sum_sigma]
        apply sum_congr rfl
        intro e _
        by_cases he : e 0 = pivot <;> simp [gate, term, he]
  have hzero (e : Fin (k+1) ↪ Fin n) (hm : ¬ Matches A P e) : term e = 0 := by
    unfold term
    split
    · apply sum_eq_zero
      intro a _
      apply zero
      intro ha
      apply hm
      have hprefix : (Fin.castAddEmb 2).trans
          ((splitSample (k+1) 2 (Fin n)).symm ⟨e, a⟩) = e := by
        rw [← splitSample_fst, Equiv.apply_symm_apply]
      change ∀ i j, sample A e i j = P i j
      rw [← hprefix, ← sample_sample]
      exact ha
    · rfl
  rw [leftSum, rightSum]
  let selected := (univ : Finset (Fin (k+1) ↪ Fin n)).filter (Matches A P)
  calc
    _ = selected.sum term := (Finset.sum_subtype selected (by simp [selected]) term).symm
    _ = _ := Finset.sum_filter_of_ne (p := Matches A P)
      (fun e _ hne => by by_contra hm; exact hne (hzero e hm))

/-- Compact root events whose first vertex is the distinguished vertex. -/
def pinnedCompactRootLists {n k : ℕ} (A : AdjMatrix n) (P : AdjMatrix (k + 1))
    (pivot : Fin n) : List (List (Fin n)) :=
  compactRootListsFromRestricted A P pivot

private theorem sum_list_filter {α : Type*} (keep : α → Bool) (f : α → ℤ) (xs : List α) :
    ((xs.filter keep).map f).sum = (xs.map fun x => if keep x then f x else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases h : keep x <;> simp [h, ih]

theorem sum_pinnedCompactRootLists {n k : ℕ} (A : AdjMatrix n) (P : AdjMatrix (k + 1))
    (pivot : Fin n) (f : List (Fin n) → ℤ) :
    ((pinnedCompactRootLists A P pivot).map f).sum =
      (@univ _ (matchingFintype A (k + 1) P)).sum fun e =>
        if e.1 0 = pivot then f (List.ofFn e.1) else 0 := by
  unfold pinnedCompactRootLists
  rw [compactRootListsFromRestricted_eq, compactRootListsFrom_eq, sum_list_filter,
    sum_compactRootLists]
  apply sum_congr rfl
  intro e _
  simp [List.ofFn_succ]

end Erdos23Enumeration
