import DegreeFourStarScoreProjection

/-! Replace exterior deletions by checked smaller rooted catalogue entries. -/

namespace Erdos23Catalogue.DegreeFourStarCoverage

open Finset Erdos23Enumeration Erdos23Finite

private def outsideRoot {h : ℕ} (B : AdjMatrix (h + 2)) (j : Fin (h + 2)) : Bool :=
  j != 0 && !B 0 j

private theorem outsideRoot_eq {h : ℕ} (B : AdjMatrix (h + 2)) (j : Fin (h + 2)) :
    outsideRoot B j = true ↔ j ≠ 0 ∧ B 0 j = false := by
  simp [outsideRoot]

private def deletionEntry {h : ℕ} (B : AdjMatrix (h + 2)) (targets : Array ℕ)
    (j : Fin (h + 2)) (entry : ℕ × ℕ) : Bool :=
  let f := decodePerm (h + 1) (Nat.succ_pos h) entry.2
  let source := sample B j.succAboveEmb
  let target := matrix (h + 1) (targets[entry.1]?.getD 0)
  decide (entry.1 < targets.size ∧ f 0 = 0 ∧ Function.Injective f ∧
    ∀ i k, source (f i) (f k) = target i k)

/-- Verify each exterior deletion's target label and rooted permutation. -/
def checkExteriorDeletionWords {h : ℕ} (B : AdjMatrix (h + 2)) (targets : Array ℕ)
    (entries : Array (ℕ × ℕ)) : Bool :=
  (List.finRange (h + 2)).all fun j =>
    if outsideRoot B j then deletionEntry B targets j (entries[j.val]?.getD (0, 0)) else true

def exteriorDeletionLookup {h : ℕ} (B : AdjMatrix (h + 2))
    (values : Array ℤ) (entries : Array (ℕ × ℕ)) : ℤ :=
  ((List.finRange (h + 2)).map fun j =>
    if outsideRoot B j then values[(entries[j.val]?.getD (0, 0)).1]?.getD 0 else 0).sum

private theorem deletionEntry_valid {h : ℕ} (B : AdjMatrix (h + 2)) (targets : Array ℕ)
    (j : Fin (h + 2)) (entry : ℕ × ℕ) (verified : deletionEntry B targets j entry = true) :
    ∃ i : Fin targets.size, i.val = entry.1 ∧ ∃ p : Equiv.Perm (Fin (h + 1)),
      p 0 = 0 ∧ relabel (sample B j.succAboveEmb) p = matrix (h + 1) targets[i.val] := by
  obtain ⟨bound, root, inj, adj⟩ := of_decide_eq_true verified
  let f := decodePerm (h + 1) (Nat.succ_pos h) entry.2
  let p := Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩
  refine ⟨⟨entry.1, bound⟩, rfl, p, root, ?_⟩
  funext x y
  change sample B j.succAboveEmb (f x) (f y) = _
  simpa only [f, Array.getElem?_eq_getElem bound, Option.getD_some] using adj x y

theorem exteriorDeletionLookup_eq {h : ℕ} (B : AdjMatrix (h + 2)) (targets : Array ℕ)
    (values : Array ℤ) (entries : Array (ℕ × ℕ)) (score : AdjMatrix (h + 1) → ℤ)
    (invariant : ∀ A p, p 0 = 0 → score (relabel A p) = score A)
    (verified : checkExteriorDeletionWords B targets entries = true)
    (valuesCorrect : ∀ i : Fin targets.size, values[i.val]?.getD 0 = score (matrix (h + 1) targets[i.val])) :
    exteriorDeletionLookup B values entries =
      ∑ j : Fin (h + 2), if j ≠ 0 ∧ B 0 j = false then score (sample B j.succAboveEmb) else 0 := by
  have all : (List.finRange (h + 2)).toFinset = (univ : Finset (Fin (h + 2))) := by ext x; simp
  unfold exteriorDeletionLookup
  rw [← all, List.sum_toFinset _ (List.nodup_finRange _)]
  apply congrArg List.sum
  apply List.map_congr_left
  intro j _
  cases out : outsideRoot B j with
  | false =>
    have near : ¬ (j ≠ 0 ∧ B 0 j = false) := by simp [← outsideRoot_eq, out]
    simp [near]
  | true =>
    have outside := (outsideRoot_eq B j).mp out
    rw [if_pos outside]
    change values[(entries[j.val]?.getD (0, 0)).1]?.getD 0 = _
    have item := List.all_eq_true.mp verified j (List.mem_finRange j)
    simp only [out, if_true] at item
    obtain ⟨i, hi, p, root, eq⟩ := deletionEntry_valid B targets j _ item
    rw [← hi, valuesCorrect, ← eq, invariant _ _ root]

theorem scoreRows_withExteriorLookup {n h : ℕ} {context : AdjMatrix n → Fin n → Prop}
    (large : List (ℕ × SupportedRow n (h + 1) context))
    (small : List (ℕ × SupportedRow n h context)) (B : AdjMatrix (h + 2)) (pivot : degree B 0 = 4)
    (targets : Array ℕ) (values : Array ℤ) (entries : Array (ℕ × ℕ))
    (verified : checkExteriorDeletionWords B targets entries = true)
    (valuesCorrect : ∀ i : Fin targets.size, values[i.val]?.getD 0 =
      scoreRows small (matrix (h + 1) targets[i.val])) :
    scoreRows (large ++ small.map fun (w,r) => (w,r.addHostVertex)) B =
      scoreRows large B + exteriorDeletionLookup B values entries := by
  have add : scoreRows (large ++ small.map fun (w,r) => (w,r.addHostVertex)) B =
      scoreRows large B + scoreRows (small.map fun (w,r) => (w,r.addHostVertex)) B := by
    simp only [scoreRows, pinnedAverage, List.map_append, List.sum_append, pinnedSampleSum_add]
  rw [add, scoreRows_addHostVertex_exterior small B pivot,
    ← exteriorDeletionLookup_eq B targets values entries (scoreRows small)
      (fun _ _ fixed => pinnedAverage_relabel _ _ _ fixed) verified valuesCorrect]

end Erdos23Catalogue.DegreeFourStarCoverage
