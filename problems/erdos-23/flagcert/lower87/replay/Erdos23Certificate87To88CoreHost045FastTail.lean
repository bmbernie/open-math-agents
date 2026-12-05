import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded45 : Array Nat := #[0x1e, 0x61, 0x1, 0x1, 0x1, 0x82, 0x2, 0x20]
def V45 : Matrix 8 := fromRows 8 padded45

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue45Part0 : tail0 V45 = (226166240536478947375430400) := by
  decide +kernel

theorem tailValue45Part1 : tail1 V45 = (-147811916172512696725382400) := by
  decide +kernel

theorem tailValue45Part2 : tail2 V45 = (-79228149176421430295616000) := by
  decide +kernel

theorem tailValue45Part3 : tail3 V45 = (39140279533303876770969600) := by
  decide +kernel

theorem tailValue45Part4 : tail4 V45 = (0) := by
  decide +kernel

theorem tailValue45 : tail V45 = (38266454720848697125401600) := by
  unfold tail
  rw [tailValue45Part0, tailValue45Part1, tailValue45Part2, tailValue45Part3, tailValue45Part4]
  decide +kernel

end Erdos23Certificate87To88Core
