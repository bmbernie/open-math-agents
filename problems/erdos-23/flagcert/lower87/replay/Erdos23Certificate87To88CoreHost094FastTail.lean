import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded94 : Array Nat := #[0x6, 0xc9, 0x51, 0x22, 0x24, 0x18, 0x6, 0x2]
def V94 : Matrix 8 := fromRows 8 padded94

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue94Part0 : tail0 V94 = (-26356701412189791095932800) := by
  decide +kernel

theorem tailValue94Part1 : tail1 V94 = (25078964581036234553241600) := by
  decide +kernel

theorem tailValue94Part2 : tail2 V94 = (-22339851113710196007072000) := by
  decide +kernel

theorem tailValue94Part3 : tail3 V94 = (-3310557100922783658096000) := by
  decide +kernel

theorem tailValue94Part4 : tail4 V94 = (54664547764722183315936000) := by
  decide +kernel

theorem tailValue94 : tail V94 = (27736402718935647108076800) := by
  unfold tail
  rw [tailValue94Part0, tailValue94Part1, tailValue94Part2, tailValue94Part3, tailValue94Part4]
  decide +kernel

end Erdos23Certificate87To88Core
