import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded84 : Array Nat := #[0x46, 0x9, 0x11, 0x22, 0x24, 0x18, 0x1, 0x0]
def V84 : Matrix 8 := fromRows 8 padded84

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue84Part0 : tail0 V84 = (-67187474202484625204544000) := by
  decide +kernel

theorem tailValue84Part1 : tail1 V84 = (75958933402654398736099200) := by
  decide +kernel

theorem tailValue84Part2 : tail2 V84 = (-10636164931968018869472000) := by
  decide +kernel

theorem tailValue84Part3 : tail3 V84 = (-9553146120032482986768000) := by
  decide +kernel

theorem tailValue84Part4 : tail4 V84 = (-1121634287587066724371200) := by
  decide +kernel

theorem tailValue84 : tail V84 = (-12539486139417795049056000) := by
  unfold tail
  rw [tailValue84Part0, tailValue84Part1, tailValue84Part2, tailValue84Part3, tailValue84Part4]
  decide +kernel

end Erdos23Certificate87To88Core
