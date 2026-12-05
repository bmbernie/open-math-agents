import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded43 : Array Nat := #[0x1e, 0xe1, 0x1, 0x1, 0x1, 0x2, 0x2, 0x2]
def V43 : Matrix 8 := fromRows 8 padded43

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue43Part0 : tail0 V43 = (-515724530729895695451801600) := by
  decide +kernel

theorem tailValue43Part1 : tail1 V43 = (0) := by
  decide +kernel

theorem tailValue43Part2 : tail2 V43 = (-68657102973954104426668800) := by
  decide +kernel

theorem tailValue43Part3 : tail3 V43 = (0) := by
  decide +kernel

theorem tailValue43Part4 : tail4 V43 = (0) := by
  decide +kernel

theorem tailValue43 : tail V43 = (-584381633703849799878470400) := by
  unfold tail
  rw [tailValue43Part0, tailValue43Part1, tailValue43Part2, tailValue43Part3, tailValue43Part4]
  decide +kernel

end Erdos23Certificate87To88Core
