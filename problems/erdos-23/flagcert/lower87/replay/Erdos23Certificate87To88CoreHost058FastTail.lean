import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded58 : Array Nat := #[0xe, 0x31, 0x41, 0x1, 0x2, 0x2, 0x84, 0x40]
def V58 : Matrix 8 := fromRows 8 padded58

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue58Part0 : tail0 V58 = (26710733089139499827020800) := by
  decide +kernel

theorem tailValue58Part1 : tail1 V58 = (-68911986554137618354396800) := by
  decide +kernel

theorem tailValue58Part2 : tail2 V58 = (53239269494258883659107200) := by
  decide +kernel

theorem tailValue58Part3 : tail3 V58 = (-12994792957465543161043200) := by
  decide +kernel

theorem tailValue58Part4 : tail4 V58 = (0) := by
  decide +kernel

theorem tailValue58 : tail V58 = (-1956776928204778029312000) := by
  unfold tail
  rw [tailValue58Part0, tailValue58Part1, tailValue58Part2, tailValue58Part3, tailValue58Part4]
  decide +kernel

end Erdos23Certificate87To88Core
