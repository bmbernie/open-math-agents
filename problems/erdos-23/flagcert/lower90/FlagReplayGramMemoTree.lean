import Init

namespace Erd23Core

/-- Exact replacement coefficients, searched by the paired code. -/
inductive GramMemoTree where
  | empty
  | value (a b : Nat) (coefficient : Int)
  | branch (cutoff : Nat) (left right : GramMemoTree)

def checkMemoTree (coeff : Nat → Nat → Int) : GramMemoTree → Bool
  | .empty => true
  | .value a b value => decide (coeff a b = value)
  | .branch _ l r => checkMemoTree coeff l && checkMemoTree coeff r

def memoTreeCoefficient (dimension : Nat) (coeff : Nat → Nat → Int)
    (a b : Nat) : GramMemoTree → Int
  | .empty => coeff a b
  | .value i j value => if a = i ∧ b = j then value else coeff a b
  | .branch cutoff l r =>
      if a * dimension + b < cutoff then memoTreeCoefficient dimension coeff a b l
      else memoTreeCoefficient dimension coeff a b r

theorem memoTreeCoefficient_eq (dimension : Nat) (coeff : Nat → Nat → Int) (tree : GramMemoTree)
    (ok : checkMemoTree coeff tree = true) (a b : Nat) :
    memoTreeCoefficient dimension coeff a b tree = coeff a b := by
  induction tree with
  | empty => rfl
  | value i j val =>
    have correct : coeff i j = val := of_decide_eq_true ok
    by_cases hit : a = i ∧ b = j
    · obtain ⟨rfl,rfl⟩ := hit
      simpa [memoTreeCoefficient] using correct.symm
    · simp only [memoTreeCoefficient, hit, if_false]
  | branch cut left right ihl ihr =>
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp ok
    unfold memoTreeCoefficient
    split
    · exact ihl hl
    · exact ihr hr

end Erd23Core
