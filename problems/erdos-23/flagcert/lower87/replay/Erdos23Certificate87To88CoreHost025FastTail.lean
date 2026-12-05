import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded25 : Array Nat := #[0x12, 0x21, 0x48, 0x84, 0x1, 0x2, 0x4, 0x8]
def V25 : Matrix 8 := fromRows 8 padded25

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue25Part0 : tail0 V25 = (0) := by
  decide +kernel

theorem tailValue25Part1 : tail1 V25 = (-43179112038872853906739200) := by
  decide +kernel

theorem tailValue25Part2 : tail2 V25 = (25836954503144677541683200) := by
  decide +kernel

theorem tailValue25Part3 : tail3 V25 = (-37063211747621120718912000) := by
  decide +kernel

theorem tailValue25Part4 : tail4 V25 = (0) := by
  decide +kernel

theorem tailValue25 : tail V25 = (-54405369283349297083968000) := by
  unfold tail
  rw [tailValue25Part0, tailValue25Part1, tailValue25Part2, tailValue25Part3, tailValue25Part4]
  decide +kernel

end Erdos23Certificate87To88Core
