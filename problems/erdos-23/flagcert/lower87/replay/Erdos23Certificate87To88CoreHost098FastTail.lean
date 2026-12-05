import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded98 : Array Nat := #[0x6, 0x49, 0xd1, 0xa2, 0x24, 0x18, 0x6, 0xc]
def V98 : Matrix 8 := fromRows 8 padded98

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue98Part0 : tail0 V98 = (0) := by
  decide +kernel

theorem tailValue98Part1 : tail1 V98 = (-18152120911053198127737600) := by
  decide +kernel

theorem tailValue98Part2 : tail2 V98 = (37802155131408696050016000) := by
  decide +kernel

theorem tailValue98Part3 : tail3 V98 = (-67644817123433228108035200) := by
  decide +kernel

theorem tailValue98Part4 : tail4 V98 = (31022474740303659128361600) := by
  decide +kernel

theorem tailValue98 : tail V98 = (-16972308162774071057395200) := by
  unfold tail
  rw [tailValue98Part0, tailValue98Part1, tailValue98Part2, tailValue98Part3, tailValue98Part4]
  decide +kernel

end Erdos23Certificate87To88Core
