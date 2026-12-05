import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded71 : Array Nat := #[0x6, 0x9, 0x1, 0x2, 0x0, 0x0, 0x0, 0x0]
def V71 : Matrix 8 := fromRows 8 padded71

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue71Part0 : tail0 V71 = (-593289329381871135537081600) := by
  decide +kernel

theorem tailValue71Part1 : tail1 V71 = (-67388013066977299005696000) := by
  decide +kernel

theorem tailValue71Part2 : tail2 V71 = (0) := by
  decide +kernel

theorem tailValue71Part3 : tail3 V71 = (0) := by
  decide +kernel

theorem tailValue71Part4 : tail4 V71 = (0) := by
  decide +kernel

theorem tailValue71 : tail V71 = (-660677342448848434542777600) := by
  unfold tail
  rw [tailValue71Part0, tailValue71Part1, tailValue71Part2, tailValue71Part3, tailValue71Part4]
  decide +kernel

end Erdos23Certificate87To88Core
