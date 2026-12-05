import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded28 : Array Nat := #[0x12, 0x21, 0x8, 0x4, 0x41, 0x82, 0x10, 0x20]
def V28 : Matrix 8 := fromRows 8 padded28

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue28Part0 : tail0 V28 = (0) := by
  decide +kernel

theorem tailValue28Part1 : tail1 V28 = (-152493216782140717439212800) := by
  decide +kernel

theorem tailValue28Part2 : tail2 V28 = (0) := by
  decide +kernel

theorem tailValue28Part3 : tail3 V28 = (165944248964644718788886400) := by
  decide +kernel

theorem tailValue28Part4 : tail4 V28 = (0) := by
  decide +kernel

theorem tailValue28 : tail V28 = (13451032182504001349673600) := by
  unfold tail
  rw [tailValue28Part0, tailValue28Part1, tailValue28Part2, tailValue28Part3, tailValue28Part4]
  decide +kernel

end Erdos23Certificate87To88Core
