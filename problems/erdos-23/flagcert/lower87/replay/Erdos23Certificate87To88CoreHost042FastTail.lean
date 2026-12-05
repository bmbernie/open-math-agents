import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded42 : Array Nat := #[0x1e, 0x61, 0x1, 0x1, 0x1, 0x2, 0x2, 0x0]
def V42 : Matrix 8 := fromRows 8 padded42

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue42Part0 : tail0 V42 = (-457441810387900922449382400) := by
  decide +kernel

theorem tailValue42Part1 : tail1 V42 = (-131295508766226810928742400) := by
  decide +kernel

theorem tailValue42Part2 : tail2 V42 = (-86215586134331188981267200) := by
  decide +kernel

theorem tailValue42Part3 : tail3 V42 = (0) := by
  decide +kernel

theorem tailValue42Part4 : tail4 V42 = (0) := by
  decide +kernel

theorem tailValue42 : tail V42 = (-674952905288458922359392000) := by
  unfold tail
  rw [tailValue42Part0, tailValue42Part1, tailValue42Part2, tailValue42Part3, tailValue42Part4]
  decide +kernel

end Erdos23Certificate87To88Core
