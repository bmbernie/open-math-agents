import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded30 : Array Nat := #[0x6, 0x1, 0x1, 0x0, 0x0, 0x0, 0x0, 0x0]
def V30 : Matrix 8 := fromRows 8 padded30

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue30Part0 : tail0 V30 = (-846618609086727295267872000) := by
  decide +kernel

theorem tailValue30Part1 : tail1 V30 = (0) := by
  decide +kernel

theorem tailValue30Part2 : tail2 V30 = (0) := by
  decide +kernel

theorem tailValue30Part3 : tail3 V30 = (0) := by
  decide +kernel

theorem tailValue30Part4 : tail4 V30 = (0) := by
  decide +kernel

theorem tailValue30 : tail V30 = (-846618609086727295267872000) := by
  unfold tail
  rw [tailValue30Part0, tailValue30Part1, tailValue30Part2, tailValue30Part3, tailValue30Part4]
  decide +kernel

end Erdos23Certificate87To88Core
