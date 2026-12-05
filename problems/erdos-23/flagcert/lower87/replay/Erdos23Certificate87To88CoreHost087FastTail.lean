import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded87 : Array Nat := #[0x46, 0x9, 0x11, 0xa2, 0x24, 0x18, 0x1, 0x8]
def V87 : Matrix 8 := fromRows 8 padded87

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue87Part0 : tail0 V87 = (-25613370549659884934841600) := by
  decide +kernel

theorem tailValue87Part1 : tail1 V87 = (82575516237554657937945600) := by
  decide +kernel

theorem tailValue87Part2 : tail2 V87 = (-60290031174775403208436800) := by
  decide +kernel

theorem tailValue87Part3 : tail3 V87 = (2161967441947005942604800) := by
  decide +kernel

theorem tailValue87Part4 : tail4 V87 = (6792262004034434460979200) := by
  decide +kernel

theorem tailValue87 : tail V87 = (5626343959100810198251200) := by
  unfold tail
  rw [tailValue87Part0, tailValue87Part1, tailValue87Part2, tailValue87Part3, tailValue87Part4]
  decide +kernel

end Erdos23Certificate87To88Core
