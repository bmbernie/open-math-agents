import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded38 : Array Nat := #[0x3e, 0xc1, 0x1, 0x1, 0x1, 0x1, 0x2, 0x2]
def V38 : Matrix 8 := fromRows 8 padded38

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue38Part0 : tail0 V38 = (-320424856263184820106297600) := by
  decide +kernel

theorem tailValue38Part1 : tail1 V38 = (-66693780510403781449152000) := by
  decide +kernel

theorem tailValue38Part2 : tail2 V38 = (-224531504847209112539673600) := by
  decide +kernel

theorem tailValue38Part3 : tail3 V38 = (0) := by
  decide +kernel

theorem tailValue38Part4 : tail4 V38 = (0) := by
  decide +kernel

theorem tailValue38 : tail V38 = (-611650141620797714095123200) := by
  unfold tail
  rw [tailValue38Part0, tailValue38Part1, tailValue38Part2, tailValue38Part3, tailValue38Part4]
  decide +kernel

end Erdos23Certificate87To88Core
