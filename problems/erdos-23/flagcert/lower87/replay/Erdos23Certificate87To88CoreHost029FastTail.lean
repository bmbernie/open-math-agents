import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded29 : Array Nat := #[0x12, 0x1, 0x28, 0x4, 0x1, 0x4, 0x0, 0x0]
def V29 : Matrix 8 := fromRows 8 padded29

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue29Part0 : tail0 V29 = (377221642516842687798220800) := by
  decide +kernel

theorem tailValue29Part1 : tail1 V29 = (-361465850582663076570009600) := by
  decide +kernel

theorem tailValue29Part2 : tail2 V29 = (6116819741658191637273600) := by
  decide +kernel

theorem tailValue29Part3 : tail3 V29 = (0) := by
  decide +kernel

theorem tailValue29Part4 : tail4 V29 = (0) := by
  decide +kernel

theorem tailValue29 : tail V29 = (21872611675837802865484800) := by
  unfold tail
  rw [tailValue29Part0, tailValue29Part1, tailValue29Part2, tailValue29Part3, tailValue29Part4]
  decide +kernel

end Erdos23Certificate87To88Core
