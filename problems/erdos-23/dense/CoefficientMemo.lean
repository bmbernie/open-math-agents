import Mathlib.Data.Int.Basic

/-! A partially filled coefficient table with a checked index lookup. -/

namespace Erdos23Enumeration

abbrev CoefficientMemo := Array (Array (Option ℤ))

def CoefficientMemo.evaluate (memo : CoefficientMemo) (original : ℕ → ℕ → ℤ)
    (a b : ℕ) : ℤ :=
  match (memo[a]?.getD #[])[b]?.getD none with
  | some v => v
  | none => original a b

def CoefficientMemo.checkRow (memo : CoefficientMemo) (original : ℕ → ℕ → ℤ) (a : ℕ) : Bool :=
  let row := memo[a]?.getD #[]
  (List.range row.size).all fun b =>
    match row[b]?.getD none with
    | some v => decide (v = original a b)
    | none => true

theorem CoefficientMemo.evaluate_eq (memo : CoefficientMemo) (original : ℕ → ℕ → ℤ)
    (valid : ∀ a, a < memo.size → memo.checkRow original a = true) :
    memo.evaluate original = original := by
  funext a b
  by_cases ha : a < memo.size
  · let row := memo[a]
    have hm : memo[a]? = some row := Array.getElem?_eq_getElem ha
    by_cases hb : b < row.size
    · have he : row[b]? = some row[b] := Array.getElem?_eq_getElem hb
      have hh := List.all_eq_true.mp (valid a ha) b (by
        rw [hm]
        exact List.mem_range.mpr hb)
      cases hv : row[b] with
      | none => simp [CoefficientMemo.evaluate, hm, he, hv]
      | some v =>
        simp only [CoefficientMemo.evaluate, hm, Option.getD_some, he, hv]
        simpa only [hm, Option.getD_some, he, hv, decide_eq_true_eq] using hh
    · simp [CoefficientMemo.evaluate, hm, Array.getElem?_eq_none (Nat.le_of_not_gt hb)]
  · simp [CoefficientMemo.evaluate, Array.getElem?_eq_none (Nat.le_of_not_gt ha)]

end Erdos23Enumeration
