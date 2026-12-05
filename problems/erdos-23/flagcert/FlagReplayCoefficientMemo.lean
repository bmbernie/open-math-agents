import FlagReplayCore

namespace Erd23Core

private theorem lookup_mem {entries : List (Nat × Int)} {key : Nat} {value : Int}
    (found : entries.lookup key = some value) : (key, value) ∈ entries := by
  induction entries with
  | nil => simp at found
  | cons entry tail ih =>
    obtain ⟨other, score⟩ := entry
    by_cases same : key = other
    · subst other
      simp [List.lookup] at found
      simp [found]
    · have different : (key == other) = false := by
        cases bit : key == other
        · rfl
        · exact (same (beq_iff_eq.mp bit)).elim
      have next : tail.lookup key = some value := by
        simpa only [List.lookup, different] using found
      exact List.mem_cons_of_mem _ (ih next)

theorem memoCoefficient_eq (memo : CoefficientMemo) (exactCoeff : Nat → Nat → Int)
    (checked : ∀ a, a < memo.size → checkMemoRow memo exactCoeff a = true) :
    memoCoefficient memo exactCoeff = exactCoeff := by
  funext a b
  by_cases bound : a < memo.size
  · have row := List.all_eq_true.mp (checked a bound)
    unfold memoCoefficient
    cases h : (memo[a]?.getD []).lookup b with
    | none => rfl
    | some value => exact of_decide_eq_true (row (b,value) (lookup_mem h))
  · have missing := Array.getElem?_eq_none (Nat.le_of_not_gt bound)
    simp [memoCoefficient, missing]

def symmetricMemoCoefficient (memo : CoefficientMemo) (exactCoeff : Nat → Nat → Int)
    (a b : Nat) : Int :=
  memoCoefficient memo exactCoeff (min a b) (max a b)

theorem symmetricMemoCoefficient_eq (memo : CoefficientMemo) (exactCoeff : Nat → Nat → Int)
    (checked : ∀ a, a < memo.size → checkMemoRow memo exactCoeff a = true)
    (symmetric : ∀ a b, exactCoeff a b = exactCoeff b a) :
    symmetricMemoCoefficient memo exactCoeff = exactCoeff := by
  funext a b
  unfold symmetricMemoCoefficient
  rw [memoCoefficient_eq memo exactCoeff checked]
  rcases Nat.le_total a b with h | h
  · rw [Nat.min_eq_left h, Nat.max_eq_right h]
  · rw [Nat.min_eq_right h, Nat.max_eq_left h]
    exact symmetric b a

end Erd23Core
