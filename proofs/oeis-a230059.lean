import OMAStatements.S_oeis_a230059

-- A230059: equivalence of the two formulas, not the conjectural dimension count.
-- Earlier six-step arguments: https://github.com/lefttosolve2/open-math-agents/pull/274478
-- and https://github.com/lefttosolve2/open-math-agents/pull/294065 (@wardethan2000-eng).
-- This proof uses a single induction directly on the power series coefficient.

open PowerSeries OMA.S_oeis_a230059

theorem OMA.solution : type_of% @OMA.S_oeis_a230059.main := by
  -- Advancing a full period cancels the floor.
  have shift (n : ℕ) : a (n + 8) = a (n + 2) + n + 4 := by
    change ((n + 7) ^ 2 - 1) / 12 = ((n + 1) ^ 2 - 1) / 12 + n + 4
    ring_nf
    omega
  have den (x : PowerSeries ℤ) :
      (1 - x) * (1 - x^2) * (1 - x^3) = 1 - x^1 - x^2 + x^4 + x^5 - x^6 := by ring
  have num (x : PowerSeries ℤ) : x^5 * (1 + x - x^2) = x^5 + x^6 - x^7 := by ring
  rw [den, num]
  ext n
  simp only [sub_mul, add_mul, one_mul, map_sub, map_add, coeff_X_pow_mul', coeff_mk, coeff_X_pow]
  -- The six-term coefficient relation annihilates the affine increment.
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : n < 14
    · interval_cases n <;> decide
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 14 := ⟨n - 14, by omega⟩
    specialize ih (m + 8) (by omega)
    simp (disch := omega) only [if_pos, if_neg, Nat.add_sub_assoc, shift] at ih ⊢
    simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceSub] at ih ⊢
    omega
