import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded106 : Array Nat := #[0x86, 0x9, 0x51, 0x62, 0x24, 0x18, 0xc, 0x1]
def V106 : Matrix 8 := fromRows 8 padded106

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue106Part0 : tail0 V106 = (0) := by
  decide +kernel

theorem tailValue106Part1 : tail1 V106 = (-27118927379548265936400000) := by
  decide +kernel

theorem tailValue106Part2 : tail2 V106 = (85792886276727828051417600) := by
  decide +kernel

theorem tailValue106Part3 : tail3 V106 = (-58104895795948470666211200) := by
  decide +kernel

theorem tailValue106Part4 : tail4 V106 = (217951517397438802924800) := by
  decide +kernel

theorem tailValue106 : tail V106 = (787014618628530251731200) := by
  unfold tail
  rw [tailValue106Part0, tailValue106Part1, tailValue106Part2, tailValue106Part3, tailValue106Part4]
  decide +kernel

end Erdos23Certificate87To88Core
