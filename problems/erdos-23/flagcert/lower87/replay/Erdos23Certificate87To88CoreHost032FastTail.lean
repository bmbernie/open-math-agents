import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded32 : Array Nat := #[0x1e, 0x1, 0x1, 0x1, 0x1, 0x0, 0x0, 0x0]
def V32 : Matrix 8 := fromRows 8 padded32

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue32Part0 : tail0 V32 = (313861875070584795143846400) := by
  decide +kernel

theorem tailValue32Part1 : tail1 V32 = (78273666400037201375788800) := by
  decide +kernel

theorem tailValue32Part2 : tail2 V32 = (0) := by
  decide +kernel

theorem tailValue32Part3 : tail3 V32 = (0) := by
  decide +kernel

theorem tailValue32Part4 : tail4 V32 = (0) := by
  decide +kernel

theorem tailValue32 : tail V32 = (392135541470621996519635200) := by
  unfold tail
  rw [tailValue32Part0, tailValue32Part1, tailValue32Part2, tailValue32Part3, tailValue32Part4]
  decide +kernel

end Erdos23Certificate87To88Core
