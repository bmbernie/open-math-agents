import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded104 : Array Nat := #[0x86, 0x49, 0x51, 0x22, 0x24, 0x18, 0x86, 0x41]
def V104 : Matrix 8 := fromRows 8 padded104

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue104Part0 : tail0 V104 = (0) := by
  decide +kernel

theorem tailValue104Part1 : tail1 V104 = (15741375911277669419270400) := by
  decide +kernel

theorem tailValue104Part2 : tail2 V104 = (51611394196122495000854400) := by
  decide +kernel

theorem tailValue104Part3 : tail3 V104 = (839882929379414040748800) := by
  decide +kernel

theorem tailValue104Part4 : tail4 V104 = (-68115839805078713091820800) := by
  decide +kernel

theorem tailValue104 : tail V104 = (76813231700865369052800) := by
  unfold tail
  rw [tailValue104Part0, tailValue104Part1, tailValue104Part2, tailValue104Part3, tailValue104Part4]
  decide +kernel

end Erdos23Certificate87To88Core
