import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded31 : Array Nat := #[0xe, 0x1, 0x1, 0x1, 0x0, 0x0, 0x0, 0x0]
def V31 : Matrix 8 := fromRows 8 padded31

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue31Part0 : tail0 V31 = (609654046643643361774579200) := by
  decide +kernel

theorem tailValue31Part1 : tail1 V31 = (0) := by
  decide +kernel

theorem tailValue31Part2 : tail2 V31 = (0) := by
  decide +kernel

theorem tailValue31Part3 : tail3 V31 = (0) := by
  decide +kernel

theorem tailValue31Part4 : tail4 V31 = (0) := by
  decide +kernel

theorem tailValue31 : tail V31 = (609654046643643361774579200) := by
  unfold tail
  rw [tailValue31Part0, tailValue31Part1, tailValue31Part2, tailValue31Part3, tailValue31Part4]
  decide +kernel

end Erdos23Certificate87To88Core
