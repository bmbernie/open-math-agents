import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded26 : Array Nat := #[0x12, 0x21, 0x48, 0x4, 0x81, 0x2, 0x4, 0x10]
def V26 : Matrix 8 := fromRows 8 padded26

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue26Part0 : tail0 V26 = (-67221830946347419199673600) := by
  decide +kernel

theorem tailValue26Part1 : tail1 V26 = (-31638610775379779871667200) := by
  decide +kernel

theorem tailValue26Part2 : tail2 V26 = (109037487894185423832652800) := by
  decide +kernel

theorem tailValue26Part3 : tail3 V26 = (-10319368788714022970198400) := by
  decide +kernel

theorem tailValue26Part4 : tail4 V26 = (0) := by
  decide +kernel

theorem tailValue26 : tail V26 = (-142322616255798208886400) := by
  unfold tail
  rw [tailValue26Part0, tailValue26Part1, tailValue26Part2, tailValue26Part3, tailValue26Part4]
  decide +kernel

end Erdos23Certificate87To88Core
