import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded57 : Array Nat := #[0xe, 0x31, 0x41, 0x1, 0x82, 0x2, 0x4, 0x10]
def V57 : Matrix 8 := fromRows 8 padded57

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue57Part0 : tail0 V57 = (0) := by
  decide +kernel

theorem tailValue57Part1 : tail1 V57 = (48882315451066171300742400) := by
  decide +kernel

theorem tailValue57Part2 : tail2 V57 = (-18848553696836157696480000) := by
  decide +kernel

theorem tailValue57Part3 : tail3 V57 = (-20633627779590613630636800) := by
  decide +kernel

theorem tailValue57Part4 : tail4 V57 = (0) := by
  decide +kernel

theorem tailValue57 : tail V57 = (9400133974639399973625600) := by
  unfold tail
  rw [tailValue57Part0, tailValue57Part1, tailValue57Part2, tailValue57Part3, tailValue57Part4]
  decide +kernel

end Erdos23Certificate87To88Core
