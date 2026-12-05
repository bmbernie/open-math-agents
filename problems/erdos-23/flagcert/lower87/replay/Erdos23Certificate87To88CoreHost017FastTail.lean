import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded17 : Array Nat := #[0x32, 0x41, 0x88, 0x4, 0x1, 0x1, 0x2, 0x4]
def V17 : Matrix 8 := fromRows 8 padded17

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue17Part0 : tail0 V17 = (-14351371469332210194825600) := by
  decide +kernel

theorem tailValue17Part1 : tail1 V17 = (-117841270476008729828505600) := by
  decide +kernel

theorem tailValue17Part2 : tail2 V17 = (70444903399096405959648000) := by
  decide +kernel

theorem tailValue17Part3 : tail3 V17 = (-1595383919718112884441600) := by
  decide +kernel

theorem tailValue17Part4 : tail4 V17 = (0) := by
  decide +kernel

theorem tailValue17 : tail V17 = (-63343122465962646948124800) := by
  unfold tail
  rw [tailValue17Part0, tailValue17Part1, tailValue17Part2, tailValue17Part3, tailValue17Part4]
  decide +kernel

end Erdos23Certificate87To88Core
