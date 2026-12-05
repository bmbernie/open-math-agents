import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded92 : Array Nat := #[0x6, 0x49, 0x51, 0x22, 0x24, 0x18, 0x6, 0x0]
def V92 : Matrix 8 := fromRows 8 padded92

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue92Part0 : tail0 V92 = (-28390232400005454114105600) := by
  decide +kernel

theorem tailValue92Part1 : tail1 V92 = (54288981379755661521369600) := by
  decide +kernel

theorem tailValue92Part2 : tail2 V92 = (-13248593453704971271507200) := by
  decide +kernel

theorem tailValue92Part3 : tail3 V92 = (3735100616544000000000000) := by
  decide +kernel

theorem tailValue92Part4 : tail4 V92 = (-3309433772322620161920000) := by
  decide +kernel

theorem tailValue92 : tail V92 = (13075822370266615973836800) := by
  unfold tail
  rw [tailValue92Part0, tailValue92Part1, tailValue92Part2, tailValue92Part3, tailValue92Part4]
  decide +kernel

end Erdos23Certificate87To88Core
