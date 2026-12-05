import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded77 : Array Nat := #[0x6, 0x9, 0x9, 0x6, 0x60, 0x90, 0x90, 0x60]
def V77 : Matrix 8 := fromRows 8 padded77

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue77Part0 : tail0 V77 = (0) := by
  decide +kernel

theorem tailValue77Part1 : tail1 V77 = (25378625228172612482073600) := by
  decide +kernel

theorem tailValue77Part2 : tail2 V77 = (-12039544398423992246784000) := by
  decide +kernel

theorem tailValue77Part3 : tail3 V77 = (0) := by
  decide +kernel

theorem tailValue77Part4 : tail4 V77 = (-827400074742472683898368000) := by
  decide +kernel

theorem tailValue77 : tail V77 = (-814060993912724063663078400) := by
  unfold tail
  rw [tailValue77Part0, tailValue77Part1, tailValue77Part2, tailValue77Part3, tailValue77Part4]
  decide +kernel

end Erdos23Certificate87To88Core
