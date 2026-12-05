import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded105 : Array Nat := #[0x6, 0x9, 0x51, 0x62, 0x24, 0x18, 0xc, 0x0]
def V105 : Matrix 8 := fromRows 8 padded105

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue105Part0 : tail0 V105 = (0) := by
  decide +kernel

theorem tailValue105Part1 : tail1 V105 = (-21376687206358632247948800) := by
  decide +kernel

theorem tailValue105Part2 : tail2 V105 = (19501022331417600000000000) := by
  decide +kernel

theorem tailValue105Part3 : tail3 V105 = (9751749458934144571776000) := by
  decide +kernel

theorem tailValue105Part4 : tail4 V105 = (-6193214807292310284288000) := by
  decide +kernel

theorem tailValue105 : tail V105 = (1682869776700802039539200) := by
  unfold tail
  rw [tailValue105Part0, tailValue105Part1, tailValue105Part2, tailValue105Part3, tailValue105Part4]
  decide +kernel

end Erdos23Certificate87To88Core
