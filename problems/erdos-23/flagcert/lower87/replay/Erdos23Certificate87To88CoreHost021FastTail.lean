import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded21 : Array Nat := #[0x32, 0x1, 0xc8, 0x4, 0x1, 0x1, 0x4, 0x4]
def V21 : Matrix 8 := fromRows 8 padded21

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue21Part0 : tail0 V21 = (-148145631740283279246508800) := by
  decide +kernel

theorem tailValue21Part1 : tail1 V21 = (0) := by
  decide +kernel

theorem tailValue21Part2 : tail2 V21 = (60348707587482078924864000) := by
  decide +kernel

theorem tailValue21Part3 : tail3 V21 = (0) := by
  decide +kernel

theorem tailValue21Part4 : tail4 V21 = (0) := by
  decide +kernel

theorem tailValue21 : tail V21 = (-87796924152801200321644800) := by
  unfold tail
  rw [tailValue21Part0, tailValue21Part1, tailValue21Part2, tailValue21Part3, tailValue21Part4]
  decide +kernel

end Erdos23Certificate87To88Core
