import Erdos23RegularEightPreparedTable

/-! Check a coefficient matrix a row at a time to bound kernel memory. -/

namespace Erdos23Enumeration

open Erdos23RegularEight

def preparedGramRowOK (T : SparseMomentTable) (vectors : DenseMomentVectors) (i : ℕ) : Bool :=
  (List.range T.codes.length).all fun j =>
    decide ((T.values[i]?.getD #[])[j]?.getD 0 = vectorCoefficient vectors i j)

theorem checkedPreparedGramRows (T : SparseMomentTable) (vectors : DenseMomentVectors)
    (checked : ∀ i : Fin T.codes.length, preparedGramRowOK T vectors i.val = true) :
    checkPreparedTable T vectors = true := by
  apply List.all_eq_true.2
  intro i hi
  exact checked ⟨i, List.mem_range.mp hi⟩

end Erdos23Enumeration
