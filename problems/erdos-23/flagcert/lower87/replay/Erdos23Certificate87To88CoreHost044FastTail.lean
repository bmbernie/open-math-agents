import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded44 : Array Nat := #[0x1e, 0x61, 0x81, 0x1, 0x1, 0x2, 0x2, 0x4]
def V44 : Matrix 8 := fromRows 8 padded44

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue44Part0 : tail0 V44 = (203298749121435662398464000) := by
  decide +kernel

theorem tailValue44Part1 : tail1 V44 = (-87203508155477693108582400) := by
  decide +kernel

theorem tailValue44Part2 : tail2 V44 = (-47501578691709505125638400) := by
  decide +kernel

theorem tailValue44Part3 : tail3 V44 = (-25240555400605277711846400) := by
  decide +kernel

theorem tailValue44Part4 : tail4 V44 = (0) := by
  decide +kernel

theorem tailValue44 : tail V44 = (43353106873643186452396800) := by
  unfold tail
  rw [tailValue44Part0, tailValue44Part1, tailValue44Part2, tailValue44Part3, tailValue44Part4]
  decide +kernel

end Erdos23Certificate87To88Core
