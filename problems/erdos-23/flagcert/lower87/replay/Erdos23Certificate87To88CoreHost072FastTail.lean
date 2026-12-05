import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded72 : Array Nat := #[0x6, 0x9, 0x11, 0x2, 0x4, 0x0, 0x0, 0x0]
def V72 : Matrix 8 := fromRows 8 padded72

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue72Part0 : tail0 V72 = (382487767084462090347936000) := by
  decide +kernel

theorem tailValue72Part1 : tail1 V72 = (-331828713978906558259324800) := by
  decide +kernel

theorem tailValue72Part2 : tail2 V72 = (0) := by
  decide +kernel

theorem tailValue72Part3 : tail3 V72 = (0) := by
  decide +kernel

theorem tailValue72Part4 : tail4 V72 = (0) := by
  decide +kernel

theorem tailValue72 : tail V72 = (50659053105555532088611200) := by
  unfold tail
  rw [tailValue72Part0, tailValue72Part1, tailValue72Part2, tailValue72Part3, tailValue72Part4]
  decide +kernel

end Erdos23Certificate87To88Core
