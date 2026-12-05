import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded83 : Array Nat := #[0x6, 0x9, 0x11, 0x22, 0x24, 0x18, 0x80, 0x40]
def V83 : Matrix 8 := fromRows 8 padded83

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue83Part0 : tail0 V83 = (0) := by
  decide +kernel

theorem tailValue83Part1 : tail1 V83 = (-26261877595984483163904000) := by
  decide +kernel

theorem tailValue83Part2 : tail2 V83 = (0) := by
  decide +kernel

theorem tailValue83Part3 : tail3 V83 = (65571651789254653846435200) := by
  decide +kernel

theorem tailValue83Part4 : tail4 V83 = (10121362776000000000000000) := by
  decide +kernel

theorem tailValue83 : tail V83 = (49431136969270170682531200) := by
  unfold tail
  rw [tailValue83Part0, tailValue83Part1, tailValue83Part2, tailValue83Part3, tailValue83Part4]
  decide +kernel

end Erdos23Certificate87To88Core
