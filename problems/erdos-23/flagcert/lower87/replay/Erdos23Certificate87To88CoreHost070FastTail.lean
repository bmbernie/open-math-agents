import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded70 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x22, 0x50, 0xa0, 0x40]
def V70 : Matrix 8 := fromRows 8 padded70

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue70Part0 : tail0 V70 = (-59014238871757370798352000) := by
  decide +kernel

theorem tailValue70Part1 : tail1 V70 = (12678349212190319138928000) := by
  decide +kernel

theorem tailValue70Part2 : tail2 V70 = (25141724522605149408048000) := by
  decide +kernel

theorem tailValue70Part3 : tail3 V70 = (-8652606855425561457676800) := by
  decide +kernel

theorem tailValue70Part4 : tail4 V70 = (0) := by
  decide +kernel

theorem tailValue70 : tail V70 = (-29846771992387463709052800) := by
  unfold tail
  rw [tailValue70Part0, tailValue70Part1, tailValue70Part2, tailValue70Part3, tailValue70Part4]
  decide +kernel

end Erdos23Certificate87To88Core
