import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded63 : Array Nat := #[0xe, 0x11, 0x21, 0x1, 0xc2, 0x4, 0x10, 0x10]
def V63 : Matrix 8 := fromRows 8 padded63

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue63Part0 : tail0 V63 = (-82186012461233922410764800) := by
  decide +kernel

theorem tailValue63Part1 : tail1 V63 = (19108763893890666457488000) := by
  decide +kernel

theorem tailValue63Part2 : tail2 V63 = (52261167970852010230108800) := by
  decide +kernel

theorem tailValue63Part3 : tail3 V63 = (2159702038551356473420800) := by
  decide +kernel

theorem tailValue63Part4 : tail4 V63 = (0) := by
  decide +kernel

theorem tailValue63 : tail V63 = (-8656378557939889249747200) := by
  unfold tail
  rw [tailValue63Part0, tailValue63Part1, tailValue63Part2, tailValue63Part3, tailValue63Part4]
  decide +kernel

end Erdos23Certificate87To88Core
