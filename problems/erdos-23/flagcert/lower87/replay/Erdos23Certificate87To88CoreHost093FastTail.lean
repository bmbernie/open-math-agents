import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded93 : Array Nat := #[0x86, 0x49, 0x51, 0x22, 0x24, 0x18, 0x6, 0x1]
def V93 : Matrix 8 := fromRows 8 padded93

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue93Part0 : tail0 V93 = (0) := by
  decide +kernel

theorem tailValue93Part1 : tail1 V93 = (17376568374352341901478400) := by
  decide +kernel

theorem tailValue93Part2 : tail2 V93 = (-23123052532237917827520000) := by
  decide +kernel

theorem tailValue93Part3 : tail3 V93 = (-11887361098482634553059200) := by
  decide +kernel

theorem tailValue93Part4 : tail4 V93 = (-9293987478370551455788800) := by
  decide +kernel

theorem tailValue93 : tail V93 = (-26927832734738761934889600) := by
  unfold tail
  rw [tailValue93Part0, tailValue93Part1, tailValue93Part2, tailValue93Part3, tailValue93Part4]
  decide +kernel

end Erdos23Certificate87To88Core
