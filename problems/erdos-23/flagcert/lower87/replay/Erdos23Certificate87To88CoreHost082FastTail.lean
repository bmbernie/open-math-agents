import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded82 : Array Nat := #[0x6, 0x9, 0x11, 0x22, 0x24, 0x18, 0x0, 0x0]
def V82 : Matrix 8 := fromRows 8 padded82

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue82Part0 : tail0 V82 = (-171626554409239048639910400) := by
  decide +kernel

theorem tailValue82Part1 : tail1 V82 = (174590227516477680684345600) := by
  decide +kernel

theorem tailValue82Part2 : tail2 V82 = (0) := by
  decide +kernel

theorem tailValue82Part3 : tail3 V82 = (0) := by
  decide +kernel

theorem tailValue82Part4 : tail4 V82 = (-1652467392000000000000000) := by
  decide +kernel

theorem tailValue82 : tail V82 = (1311205715238632044435200) := by
  unfold tail
  rw [tailValue82Part0, tailValue82Part1, tailValue82Part2, tailValue82Part3, tailValue82Part4]
  decide +kernel

end Erdos23Certificate87To88Core
