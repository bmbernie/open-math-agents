import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded99 : Array Nat := #[0x6, 0x49, 0x51, 0xa2, 0xa4, 0x18, 0x6, 0x18]
def V99 : Matrix 8 := fromRows 8 padded99

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue99Part0 : tail0 V99 = (0) := by
  decide +kernel

theorem tailValue99Part1 : tail1 V99 = (6685384939806325100544000) := by
  decide +kernel

theorem tailValue99Part2 : tail2 V99 = (64071792983203351540300800) := by
  decide +kernel

theorem tailValue99Part3 : tail3 V99 = (-2451667328640000000000000) := by
  decide +kernel

theorem tailValue99Part4 : tail4 V99 = (-85025658406727720850816000) := by
  decide +kernel

theorem tailValue99 : tail V99 = (-16720147812358044209971200) := by
  unfold tail
  rw [tailValue99Part0, tailValue99Part1, tailValue99Part2, tailValue99Part3, tailValue99Part4]
  decide +kernel

end Erdos23Certificate87To88Core
