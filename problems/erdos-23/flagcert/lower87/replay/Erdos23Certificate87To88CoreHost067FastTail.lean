import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded67 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x62, 0x10, 0x10, 0x0]
def V67 : Matrix 8 := fromRows 8 padded67

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue67Part0 : tail0 V67 = (4733131209979444785676800) := by
  decide +kernel

theorem tailValue67Part1 : tail1 V67 = (36848543298723012189542400) := by
  decide +kernel

theorem tailValue67Part2 : tail2 V67 = (6703741182696688968192000) := by
  decide +kernel

theorem tailValue67Part3 : tail3 V67 = (0) := by
  decide +kernel

theorem tailValue67Part4 : tail4 V67 = (0) := by
  decide +kernel

theorem tailValue67 : tail V67 = (48285415691399145943411200) := by
  unfold tail
  rw [tailValue67Part0, tailValue67Part1, tailValue67Part2, tailValue67Part3, tailValue67Part4]
  decide +kernel

end Erdos23Certificate87To88Core
