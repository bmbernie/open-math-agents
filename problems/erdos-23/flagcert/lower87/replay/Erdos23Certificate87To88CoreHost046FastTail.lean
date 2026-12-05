import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded46 : Array Nat := #[0x1e, 0x21, 0x41, 0x1, 0x1, 0x2, 0x4, 0x0]
def V46 : Matrix 8 := fromRows 8 padded46

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue46Part0 : tail0 V46 = (17609834358850989269433600) := by
  decide +kernel

theorem tailValue46Part1 : tail1 V46 = (-15138201637860106910313600) := by
  decide +kernel

theorem tailValue46Part2 : tail2 V46 = (-35164069120479565106956800) := by
  decide +kernel

theorem tailValue46Part3 : tail3 V46 = (3499283545210178202758400) := by
  decide +kernel

theorem tailValue46Part4 : tail4 V46 = (0) := by
  decide +kernel

theorem tailValue46 : tail V46 = (-29193152854278504545078400) := by
  unfold tail
  rw [tailValue46Part0, tailValue46Part1, tailValue46Part2, tailValue46Part3, tailValue46Part4]
  decide +kernel

end Erdos23Certificate87To88Core
