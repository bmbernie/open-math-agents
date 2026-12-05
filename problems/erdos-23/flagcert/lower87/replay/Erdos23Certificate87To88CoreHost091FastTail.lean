import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded91 : Array Nat := #[0x46, 0x9, 0x11, 0x22, 0x24, 0x98, 0x81, 0x60]
def V91 : Matrix 8 := fromRows 8 padded91

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue91Part0 : tail0 V91 = (0) := by
  decide +kernel

theorem tailValue91Part1 : tail1 V91 = (22539343066215479458675200) := by
  decide +kernel

theorem tailValue91Part2 : tail2 V91 = (-25496579651315189047603200) := by
  decide +kernel

theorem tailValue91Part3 : tail3 V91 = (-59553217359470731711924800) := by
  decide +kernel

theorem tailValue91Part4 : tail4 V91 = (-23780888322119194114137600) := by
  decide +kernel

theorem tailValue91 : tail V91 = (-86291342266689635414990400) := by
  unfold tail
  rw [tailValue91Part0, tailValue91Part1, tailValue91Part2, tailValue91Part3, tailValue91Part4]
  decide +kernel

end Erdos23Certificate87To88Core
