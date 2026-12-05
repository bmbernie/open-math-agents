import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded96 : Array Nat := #[0x6, 0x49, 0x51, 0xa2, 0x24, 0x18, 0x6, 0x8]
def V96 : Matrix 8 := fromRows 8 padded96

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue96Part0 : tail0 V96 = (0) := by
  decide +kernel

theorem tailValue96Part1 : tail1 V96 = (-3144051992135744486121600) := by
  decide +kernel

theorem tailValue96Part2 : tail2 V96 = (-36840637464896865624288000) := by
  decide +kernel

theorem tailValue96Part3 : tail3 V96 = (13189528436471560091577600) := by
  decide +kernel

theorem tailValue96Part4 : tail4 V96 = (6327948822831453561379200) := by
  decide +kernel

theorem tailValue96 : tail V96 = (-20467212197729596457452800) := by
  unfold tail
  rw [tailValue96Part0, tailValue96Part1, tailValue96Part2, tailValue96Part3, tailValue96Part4]
  decide +kernel

end Erdos23Certificate87To88Core
