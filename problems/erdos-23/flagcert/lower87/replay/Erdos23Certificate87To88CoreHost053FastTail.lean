import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded53 : Array Nat := #[0xe, 0x31, 0x1, 0x1, 0x2, 0x2, 0x0, 0x0]
def V53 : Matrix 8 := fromRows 8 padded53

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue53Part0 : tail0 V53 = (-416747435766109720098508800) := by
  decide +kernel

theorem tailValue53Part1 : tail1 V53 = (-283011735091776088582425600) := by
  decide +kernel

theorem tailValue53Part2 : tail2 V53 = (-3503694184931235238905600) := by
  decide +kernel

theorem tailValue53Part3 : tail3 V53 = (0) := by
  decide +kernel

theorem tailValue53Part4 : tail4 V53 = (0) := by
  decide +kernel

theorem tailValue53 : tail V53 = (-703262865042817043919840000) := by
  unfold tail
  rw [tailValue53Part0, tailValue53Part1, tailValue53Part2, tailValue53Part3, tailValue53Part4]
  decide +kernel

end Erdos23Certificate87To88Core
