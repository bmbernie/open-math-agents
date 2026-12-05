import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded62 : Array Nat := #[0xe, 0x11, 0x21, 0x1, 0x42, 0x4, 0x10, 0x0]
def V62 : Matrix 8 := fromRows 8 padded62

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue62Part0 : tail0 V62 = (-124814247246152778675590400) := by
  decide +kernel

theorem tailValue62Part1 : tail1 V62 = (85575611930096790922291200) := by
  decide +kernel

theorem tailValue62Part2 : tail2 V62 = (4256860910473233424137600) := by
  decide +kernel

theorem tailValue62Part3 : tail3 V62 = (15360221601424399010313600) := by
  decide +kernel

theorem tailValue62Part4 : tail4 V62 = (0) := by
  decide +kernel

theorem tailValue62 : tail V62 = (-19621552804158355318848000) := by
  unfold tail
  rw [tailValue62Part0, tailValue62Part1, tailValue62Part2, tailValue62Part3, tailValue62Part4]
  decide +kernel

end Erdos23Certificate87To88Core
