import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded61 : Array Nat := #[0xe, 0x11, 0x21, 0x41, 0x82, 0x4, 0x8, 0x10]
def V61 : Matrix 8 := fromRows 8 padded61

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue61Part0 : tail0 V61 = (0) := by
  decide +kernel

theorem tailValue61Part1 : tail1 V61 = (-60313747305204895522665600) := by
  decide +kernel

theorem tailValue61Part2 : tail2 V61 = (22156173501214020328972800) := by
  decide +kernel

theorem tailValue61Part3 : tail3 V61 = (45878446795326349683813600) := by
  decide +kernel

theorem tailValue61Part4 : tail4 V61 = (0) := by
  decide +kernel

theorem tailValue61 : tail V61 = (7720872991335474490120800) := by
  unfold tail
  rw [tailValue61Part0, tailValue61Part1, tailValue61Part2, tailValue61Part3, tailValue61Part4]
  decide +kernel

end Erdos23Certificate87To88Core
