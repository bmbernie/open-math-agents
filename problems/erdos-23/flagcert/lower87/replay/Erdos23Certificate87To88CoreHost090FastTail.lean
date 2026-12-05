import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded90 : Array Nat := #[0x46, 0x89, 0x11, 0x22, 0x24, 0x18, 0x81, 0x42]
def V90 : Matrix 8 := fromRows 8 padded90

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue90Part0 : tail0 V90 = (0) := by
  decide +kernel

theorem tailValue90Part1 : tail1 V90 = (3248941909603717906732800) := by
  decide +kernel

theorem tailValue90Part2 : tail2 V90 = (5231831050404976104172800) := by
  decide +kernel

theorem tailValue90Part3 : tail3 V90 = (86402738061120441602131200) := by
  decide +kernel

theorem tailValue90Part4 : tail4 V90 = (-110135231126852030015827200) := by
  decide +kernel

theorem tailValue90 : tail V90 = (-15251720105722894402790400) := by
  unfold tail
  rw [tailValue90Part0, tailValue90Part1, tailValue90Part2, tailValue90Part3, tailValue90Part4]
  decide +kernel

end Erdos23Certificate87To88Core
