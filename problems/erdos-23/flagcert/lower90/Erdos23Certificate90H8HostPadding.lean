import FlagReplayCoreProof

namespace Erdos23Certificate90H8
open Erdos23Enumeration

def verifyPadded (word : ℕ) (padding : Array ℕ) : Bool :=
  (List.finRange 8).all fun i => (List.finRange 8).all fun j =>
    Erd23Core.fromRows 8 padding i j == matrix 8 word i j

theorem padded_eq (word : ℕ) (padding : Array ℕ) (checked : verifyPadded word padding = true) :
    Erd23Core.fromRows 8 padding = matrix 8 word := by
  funext i j
  have hi := List.all_eq_true.mp checked i (List.mem_finRange i)
  exact beq_iff_eq.mp (List.all_eq_true.mp hi j (List.mem_finRange j))

end Erdos23Certificate90H8
