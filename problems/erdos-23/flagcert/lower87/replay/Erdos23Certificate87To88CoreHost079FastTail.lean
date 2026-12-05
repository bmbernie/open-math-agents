import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded79 : Array Nat := #[0x86, 0x9, 0x11, 0x22, 0x44, 0x48, 0x30, 0x1]
def V79 : Matrix 8 := fromRows 8 padded79

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue79Part0 : tail0 V79 = (0) := by
  decide +kernel

theorem tailValue79Part1 : tail1 V79 = (-54436670829652935212352000) := by
  decide +kernel

theorem tailValue79Part2 : tail2 V79 = (-14803700041112252572041600) := by
  decide +kernel

theorem tailValue79Part3 : tail3 V79 = (19303107502305781817481600) := by
  decide +kernel

theorem tailValue79Part4 : tail4 V79 = (0) := by
  decide +kernel

theorem tailValue79 : tail V79 = (-49937263368459405966912000) := by
  unfold tail
  rw [tailValue79Part0, tailValue79Part1, tailValue79Part2, tailValue79Part3, tailValue79Part4]
  decide +kernel

end Erdos23Certificate87To88Core
