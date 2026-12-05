import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded102 : Array Nat := #[0x86, 0x49, 0x51, 0x22, 0x24, 0x98, 0x6, 0x21]
def V102 : Matrix 8 := fromRows 8 padded102

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue102Part0 : tail0 V102 = (0) := by
  decide +kernel

theorem tailValue102Part1 : tail1 V102 = (-10692799602141134924697600) := by
  decide +kernel

theorem tailValue102Part2 : tail2 V102 = (9947078642632760735500800) := by
  decide +kernel

theorem tailValue102Part3 : tail3 V102 = (-5663560162399966804464000) := by
  decide +kernel

theorem tailValue102Part4 : tail4 V102 = (-28327963544747012925945600) := by
  decide +kernel

theorem tailValue102 : tail V102 = (-34737244666655353919606400) := by
  unfold tail
  rw [tailValue102Part0, tailValue102Part1, tailValue102Part2, tailValue102Part3, tailValue102Part4]
  decide +kernel

end Erdos23Certificate87To88Core
