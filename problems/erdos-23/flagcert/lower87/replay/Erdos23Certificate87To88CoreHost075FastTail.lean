import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded75 : Array Nat := #[0x6, 0x9, 0x11, 0x22, 0x44, 0x88, 0x10, 0x20]
def V75 : Matrix 8 := fromRows 8 padded75

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue75Part0 : tail0 V75 = (0) := by
  decide +kernel

theorem tailValue75Part1 : tail1 V75 = (-58762427633561119138675200) := by
  decide +kernel

theorem tailValue75Part2 : tail2 V75 = (35371228301442995383497600) := by
  decide +kernel

theorem tailValue75Part3 : tail3 V75 = (12234111213284404044470400) := by
  decide +kernel

theorem tailValue75Part4 : tail4 V75 = (0) := by
  decide +kernel

theorem tailValue75 : tail V75 = (-11157088118833719710707200) := by
  unfold tail
  rw [tailValue75Part0, tailValue75Part1, tailValue75Part2, tailValue75Part3, tailValue75Part4]
  decide +kernel

end Erdos23Certificate87To88Core
