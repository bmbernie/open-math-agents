import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded18 : Array Nat := #[0x32, 0x41, 0x8, 0x4, 0x81, 0x1, 0x2, 0x10]
def V18 : Matrix 8 := fromRows 8 padded18

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue18Part0 : tail0 V18 = (0) := by
  decide +kernel

theorem tailValue18Part1 : tail1 V18 = (-149118684793726329889862400) := by
  decide +kernel

theorem tailValue18Part2 : tail2 V18 = (20772517384578414973132800) := by
  decide +kernel

theorem tailValue18Part3 : tail3 V18 = (114717625543104082298289600) := by
  decide +kernel

theorem tailValue18Part4 : tail4 V18 = (0) := by
  decide +kernel

theorem tailValue18 : tail V18 = (-13628541866043832618440000) := by
  unfold tail
  rw [tailValue18Part0, tailValue18Part1, tailValue18Part2, tailValue18Part3, tailValue18Part4]
  decide +kernel

end Erdos23Certificate87To88Core
