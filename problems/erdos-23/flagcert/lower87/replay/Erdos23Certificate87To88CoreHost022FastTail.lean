import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded22 : Array Nat := #[0x32, 0x1, 0x48, 0x84, 0x1, 0x1, 0x4, 0x8]
def V22 : Matrix 8 := fromRows 8 padded22

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue22Part0 : tail0 V22 = (-159853962234424804829913600) := by
  decide +kernel

theorem tailValue22Part1 : tail1 V22 = (-36808510908322783892736000) := by
  decide +kernel

theorem tailValue22Part2 : tail2 V22 = (108381597151299105784838400) := by
  decide +kernel

theorem tailValue22Part3 : tail3 V22 = (1957641332858695439424000) := by
  decide +kernel

theorem tailValue22Part4 : tail4 V22 = (0) := by
  decide +kernel

theorem tailValue22 : tail V22 = (-86323234658589787498387200) := by
  unfold tail
  rw [tailValue22Part0, tailValue22Part1, tailValue22Part2, tailValue22Part3, tailValue22Part4]
  decide +kernel

end Erdos23Certificate87To88Core
