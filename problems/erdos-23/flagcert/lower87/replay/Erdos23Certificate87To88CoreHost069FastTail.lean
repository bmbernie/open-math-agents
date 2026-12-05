import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded69 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x22, 0xd0, 0x20, 0x20]
def V69 : Matrix 8 := fromRows 8 padded69

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue69Part0 : tail0 V69 = (-135114503941431076999334400) := by
  decide +kernel

theorem tailValue69Part1 : tail1 V69 = (38589620064353482300646400) := by
  decide +kernel

theorem tailValue69Part2 : tail2 V69 = (6965508470872135034726400) := by
  decide +kernel

theorem tailValue69Part3 : tail3 V69 = (8535879906150693933849600) := by
  decide +kernel

theorem tailValue69Part4 : tail4 V69 = (0) := by
  decide +kernel

theorem tailValue69 : tail V69 = (-81023495500054765730112000) := by
  unfold tail
  rw [tailValue69Part0, tailValue69Part1, tailValue69Part2, tailValue69Part3, tailValue69Part4]
  decide +kernel

end Erdos23Certificate87To88Core
