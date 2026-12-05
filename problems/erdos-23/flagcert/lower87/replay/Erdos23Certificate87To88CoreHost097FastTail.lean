import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded97 : Array Nat := #[0x86, 0x49, 0x51, 0xa2, 0x24, 0x18, 0x6, 0x9]
def V97 : Matrix 8 := fromRows 8 padded97

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue97Part0 : tail0 V97 = (0) := by
  decide +kernel

theorem tailValue97Part1 : tail1 V97 = (31149846689846499252000000) := by
  decide +kernel

theorem tailValue97Part2 : tail2 V97 = (-20579985424201664529273600) := by
  decide +kernel

theorem tailValue97Part3 : tail3 V97 = (15295892882330770258982400) := by
  decide +kernel

theorem tailValue97Part4 : tail4 V97 = (-79953620786294852068204800) := by
  decide +kernel

theorem tailValue97 : tail V97 = (-54087866638319247086496000) := by
  unfold tail
  rw [tailValue97Part0, tailValue97Part1, tailValue97Part2, tailValue97Part3, tailValue97Part4]
  decide +kernel

end Erdos23Certificate87To88Core
