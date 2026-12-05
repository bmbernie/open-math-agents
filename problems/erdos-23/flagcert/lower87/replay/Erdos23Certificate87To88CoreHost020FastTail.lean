import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded20 : Array Nat := #[0x32, 0x1, 0x48, 0x4, 0x1, 0x1, 0x4, 0x0]
def V20 : Matrix 8 := fromRows 8 padded20

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue20Part0 : tail0 V20 = (-144366712322320862902742400) := by
  decide +kernel

theorem tailValue20Part1 : tail1 V20 = (81864615777606983067148800) := by
  decide +kernel

theorem tailValue20Part2 : tail2 V20 = (25657074198373094384140800) := by
  decide +kernel

theorem tailValue20Part3 : tail3 V20 = (0) := by
  decide +kernel

theorem tailValue20Part4 : tail4 V20 = (0) := by
  decide +kernel

theorem tailValue20 : tail V20 = (-36845022346340785451452800) := by
  unfold tail
  rw [tailValue20Part0, tailValue20Part1, tailValue20Part2, tailValue20Part3, tailValue20Part4]
  decide +kernel

end Erdos23Certificate87To88Core
