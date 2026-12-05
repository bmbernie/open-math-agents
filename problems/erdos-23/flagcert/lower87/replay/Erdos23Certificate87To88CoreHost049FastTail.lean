import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded49 : Array Nat := #[0x1e, 0x21, 0x1, 0x1, 0x1, 0x42, 0x20, 0x0]
def V49 : Matrix 8 := fromRows 8 padded49

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue49Part0 : tail0 V49 = (-46365936137299271690323200) := by
  decide +kernel

theorem tailValue49Part1 : tail1 V49 = (97712028156077412006067200) := by
  decide +kernel

theorem tailValue49Part2 : tail2 V49 = (-22657467781856535308208000) := by
  decide +kernel

theorem tailValue49Part3 : tail3 V49 = (0) := by
  decide +kernel

theorem tailValue49Part4 : tail4 V49 = (0) := by
  decide +kernel

theorem tailValue49 : tail V49 = (28688624236921605007536000) := by
  unfold tail
  rw [tailValue49Part0, tailValue49Part1, tailValue49Part2, tailValue49Part3, tailValue49Part4]
  decide +kernel

end Erdos23Certificate87To88Core
