import DeletionSampleReplay

/-! Check certificates for replacing vertex deletions by catalogue representatives. -/
namespace Erdos23Enumeration

open Finset

private def permutationDigit (h code : ℕ) [NeZero h] (i : Fin h) : Fin h :=
  Fin.ofNat h (code / h ^ i.val)

private def deletionWitness (witnesses : Array (ℕ × ℕ)) (j : Fin h) : ℕ × ℕ :=
  witnesses[j.val]?.getD (0,0)

private def checkDeletion {h : ℕ} [NeZero h] (word : ℕ) (targets : Array ℕ)
    (j : Fin (h + 1)) (witness : ℕ × ℕ) : Bool :=
  let f := permutationDigit h witness.2
  let target := matrix h (targets[witness.1]?.getD 0)
  let source := sample (matrix (h + 1) word) j.succAboveEmb
  decide (witness.1 < targets.size) && (List.finRange h).all fun i =>
    (List.finRange h).all fun k =>
      ((f i != f k) || (i == k)) && (source (f i) (f k) == target i k)

/-- Check that each deleted host is represented by its stated target and permutation. -/
def checkDeletionWords {h : ℕ} [NeZero h] (word : ℕ) (targets : Array ℕ)
    (witnesses : Array (ℕ × ℕ)) : Bool :=
  (List.finRange (h + 1)).all fun j => checkDeletion word targets j (deletionWitness witnesses j)

/-- Add the stored score for the representative of each deleted host. -/
def deletionLookupScore (h : ℕ) (values : Array ℤ) (witnesses : Array (ℕ × ℕ)) : ℤ :=
  ∑ j : Fin (h + 1), values[(deletionWitness witnesses j).1]?.getD 0

private theorem checkDeletion_correct {h : ℕ} [NeZero h] (word : ℕ) (targets : Array ℕ)
    (j : Fin (h + 1)) (witness : ℕ × ℕ) (check : checkDeletion word targets j witness = true) :
    ∃ i : Fin targets.size, i.val = witness.1 ∧ ∃ p : Equiv.Perm (Fin h),
      relabel (sample (matrix (h + 1) word) j.succAboveEmb) p = matrix h targets[i.val] := by
  simp only [checkDeletion, Bool.and_eq_true, decide_eq_true_eq] at check
  refine ⟨⟨witness.1, check.1⟩, rfl, ?_⟩
  let f := permutationDigit h witness.2
  have tests (i k : Fin h) : ((f i != f k) || (i == k)) = true ∧
      (sample (matrix (h + 1) word) j.succAboveEmb (f i) (f k) ==
        matrix h (targets[witness.1]?.getD 0) i k) = true := by
    simpa only [f, Bool.and_eq_true] using List.all_eq_true.mp
      (List.all_eq_true.mp check.2 i (List.mem_finRange i)) k (List.mem_finRange k)
  have inj : Function.Injective f := by
    intro i k hsame
    simpa [f, hsame] using (tests i k).1
  let p := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨p, ?_⟩
  funext i k
  change sample (matrix (h + 1) word) j.succAboveEmb (f i) (f k) = _
  simpa [f, Array.getElem?_eq_getElem check.1] using (beq_iff_eq.mp (tests i k).2)

/-- Correct target and score lookups recover the sum of the actual deletion scores. -/
theorem deletionLookupScore_eq {h : ℕ} [NeZero h] (word : ℕ) (targets : Array ℕ)
    (values : Array ℤ) (witnesses : Array (ℕ × ℕ)) (score : AdjMatrix h → ℤ)
    (invariant : ∀ A p, score (relabel A p) = score A)
    (checked : checkDeletionWords (h := h) word targets witnesses = true)
    (valuesCorrect : ∀ i : Fin targets.size, values[i.val]?.getD 0 = score (matrix h targets[i.val])) :
    deletionLookupScore h values witnesses =
      ∑ j : Fin (h + 1), score (sample (matrix (h + 1) word) j.succAboveEmb) := by
  unfold deletionLookupScore
  apply sum_congr rfl
  intro j _
  have valid := List.all_eq_true.mp checked j (List.mem_finRange j)
  obtain ⟨i, hi, p, hp⟩ := checkDeletion_correct word targets j (deletionWitness witnesses j) valid
  rw [← hi, valuesCorrect, ← hp, invariant]

/-- Split a certificate score into the full-order rows and a verified deletion lookup. -/
theorem certifiedScore_withDeletionLookup {n h lo hi : ℕ} [NeZero h]
    (large : List (ℕ × GraphRow n (h + 1) lo hi)) (small : List (ℕ × GraphRow n h lo hi))
    (word : ℕ) (targets : Array ℕ) (values : Array ℤ) (witnesses : Array (ℕ × ℕ))
    (checked : checkDeletionWords (h := h) word targets witnesses = true)
    (valuesCorrect : ∀ i : Fin targets.size,
      values[i.val]?.getD 0 = certifiedScore small (matrix h targets[i.val])) :
    certifiedScore (large ++ small.map fun (w,r) => (w,r.addHostVertex)) (matrix (h + 1) word) =
      certifiedScore large (matrix (h + 1) word) + deletionLookupScore h values witnesses := by
  calc
    _ = certifiedScore large (matrix (h + 1) word) +
        certifiedScore (small.map fun (w,r) => (w,r.addHostVertex)) (matrix (h + 1) word) := by
      simp [certifiedScore, averageNumerator, sum_add_distrib]
    _ = _ := by
      rw [certifiedScore_addHostVertex, ← deletionLookupScore_eq word targets values witnesses
        (certifiedScore small) (averageNumerator_relabel _) checked valuesCorrect]

end Erdos23Enumeration
