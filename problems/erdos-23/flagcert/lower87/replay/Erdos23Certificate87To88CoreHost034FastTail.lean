import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded34 : Array Nat := #[0x7e, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x0]
def V34 : Matrix 8 := fromRows 8 padded34

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue34Part0 : tail0 V34 = (0) := by
  decide +kernel

theorem tailValue34Part1 : tail1 V34 = (201420206333567498296800000) := by
  decide +kernel

theorem tailValue34Part2 : tail2 V34 = (306852134072789460435494400) := by
  decide +kernel

theorem tailValue34Part3 : tail3 V34 = (0) := by
  decide +kernel

theorem tailValue34Part4 : tail4 V34 = (0) := by
  decide +kernel

theorem tailValue34 : tail V34 = (508272340406356958732294400) := by
  unfold tail
  rw [tailValue34Part0, tailValue34Part1, tailValue34Part2, tailValue34Part3, tailValue34Part4]
  decide +kernel

end Erdos23Certificate87To88Core
