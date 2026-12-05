import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded56 : Array Nat := #[0xe, 0x31, 0x41, 0x81, 0x2, 0x2, 0x4, 0x8]
def V56 : Matrix 8 := fromRows 8 padded56

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue56Part0 : tail0 V56 = (17727174753629413892390400) := by
  decide +kernel

theorem tailValue56Part1 : tail1 V56 = (-82447202562547447221638400) := by
  decide +kernel

theorem tailValue56Part2 : tail2 V56 = (56035623766321700790451200) := by
  decide +kernel

theorem tailValue56Part3 : tail3 V56 = (54903792311621477375668800) := by
  decide +kernel

theorem tailValue56Part4 : tail4 V56 = (0) := by
  decide +kernel

theorem tailValue56 : tail V56 = (46219388269025144836872000) := by
  unfold tail
  rw [tailValue56Part0, tailValue56Part1, tailValue56Part2, tailValue56Part3, tailValue56Part4]
  decide +kernel

end Erdos23Certificate87To88Core
