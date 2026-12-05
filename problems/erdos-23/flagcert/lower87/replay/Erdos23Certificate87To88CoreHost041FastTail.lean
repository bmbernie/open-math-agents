import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded41 : Array Nat := #[0x1e, 0x21, 0x1, 0x1, 0x1, 0x2, 0x0, 0x0]
def V41 : Matrix 8 := fromRows 8 padded41

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue41Part0 : tail0 V41 = (-115773186041025150355200000) := by
  decide +kernel

theorem tailValue41Part1 : tail1 V41 = (101685298887965561148403200) := by
  decide +kernel

theorem tailValue41Part2 : tail2 V41 = (-7330870265694751655424000) := by
  decide +kernel

theorem tailValue41Part3 : tail3 V41 = (0) := by
  decide +kernel

theorem tailValue41Part4 : tail4 V41 = (0) := by
  decide +kernel

theorem tailValue41 : tail V41 = (-21418757418754340862220800) := by
  unfold tail
  rw [tailValue41Part0, tailValue41Part1, tailValue41Part2, tailValue41Part3, tailValue41Part4]
  decide +kernel

end Erdos23Certificate87To88Core
