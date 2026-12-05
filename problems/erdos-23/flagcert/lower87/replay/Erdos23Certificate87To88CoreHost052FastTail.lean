import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded52 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x2, 0x0, 0x0, 0x0]
def V52 : Matrix 8 := fromRows 8 padded52

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue52Part0 : tail0 V52 = (48635626381872930791596800) := by
  decide +kernel

theorem tailValue52Part1 : tail1 V52 = (-18003729173368247196307200) := by
  decide +kernel

theorem tailValue52Part2 : tail2 V52 = (0) := by
  decide +kernel

theorem tailValue52Part3 : tail3 V52 = (0) := by
  decide +kernel

theorem tailValue52Part4 : tail4 V52 = (0) := by
  decide +kernel

theorem tailValue52 : tail V52 = (30631897208504683595289600) := by
  unfold tail
  rw [tailValue52Part0, tailValue52Part1, tailValue52Part2, tailValue52Part3, tailValue52Part4]
  decide +kernel

end Erdos23Certificate87To88Core
