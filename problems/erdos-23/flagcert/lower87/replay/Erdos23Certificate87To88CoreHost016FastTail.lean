import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded16 : Array Nat := #[0x32, 0xc1, 0x8, 0x4, 0x1, 0x1, 0x2, 0x2]
def V16 : Matrix 8 := fromRows 8 padded16

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue16Part0 : tail0 V16 = (97644118402201967538912000) := by
  decide +kernel

theorem tailValue16Part1 : tail1 V16 = (-246814541261062493706892800) := by
  decide +kernel

theorem tailValue16Part2 : tail2 V16 = (139307978300449594707360000) := by
  decide +kernel

theorem tailValue16Part3 : tail3 V16 = (-5118947709141132947174400) := by
  decide +kernel

theorem tailValue16Part4 : tail4 V16 = (0) := by
  decide +kernel

theorem tailValue16 : tail V16 = (-14981392267552064407795200) := by
  unfold tail
  rw [tailValue16Part0, tailValue16Part1, tailValue16Part2, tailValue16Part3, tailValue16Part4]
  decide +kernel

end Erdos23Certificate87To88Core
