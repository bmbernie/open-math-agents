import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded36 : Array Nat := #[0x7e, 0x81, 0x1, 0x1, 0x1, 0x1, 0x1, 0x2]
def V36 : Matrix 8 := fromRows 8 padded36

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue36Part0 : tail0 V36 = (-343650288508913343733632000) := by
  decide +kernel

theorem tailValue36Part1 : tail1 V36 = (46722456558583350334560000) := by
  decide +kernel

theorem tailValue36Part2 : tail2 V36 = (424866892979876436951494400) := by
  decide +kernel

theorem tailValue36Part3 : tail3 V36 = (0) := by
  decide +kernel

theorem tailValue36Part4 : tail4 V36 = (0) := by
  decide +kernel

theorem tailValue36 : tail V36 = (127939061029546443552422400) := by
  unfold tail
  rw [tailValue36Part0, tailValue36Part1, tailValue36Part2, tailValue36Part3, tailValue36Part4]
  decide +kernel

end Erdos23Certificate87To88Core
