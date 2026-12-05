import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded50 : Array Nat := #[0x1e, 0x21, 0x1, 0x1, 0x1, 0xc2, 0x20, 0x20]
def V50 : Matrix 8 := fromRows 8 padded50

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue50Part0 : tail0 V50 = (-5623348928822877513744000) := by
  decide +kernel

theorem tailValue50Part1 : tail1 V50 = (41251470880011953296032000) := by
  decide +kernel

theorem tailValue50Part2 : tail2 V50 = (14412842445711861082713600) := by
  decide +kernel

theorem tailValue50Part3 : tail3 V50 = (0) := by
  decide +kernel

theorem tailValue50Part4 : tail4 V50 = (0) := by
  decide +kernel

theorem tailValue50 : tail V50 = (50040964396900936865001600) := by
  unfold tail
  rw [tailValue50Part0, tailValue50Part1, tailValue50Part2, tailValue50Part3, tailValue50Part4]
  decide +kernel

end Erdos23Certificate87To88Core
