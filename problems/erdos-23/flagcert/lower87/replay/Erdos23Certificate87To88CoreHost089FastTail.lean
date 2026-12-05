import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded89 : Array Nat := #[0x46, 0x9, 0x11, 0x22, 0x24, 0x18, 0x81, 0x40]
def V89 : Matrix 8 := fromRows 8 padded89

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue89Part0 : tail0 V89 = (0) := by
  decide +kernel

theorem tailValue89Part1 : tail1 V89 = (-64318166307004040608780800) := by
  decide +kernel

theorem tailValue89Part2 : tail2 V89 = (-622983358647693330537600) := by
  decide +kernel

theorem tailValue89Part3 : tail3 V89 = (48941602292293677382956000) := by
  decide +kernel

theorem tailValue89Part4 : tail4 V89 = (2802975768412933275628800) := by
  decide +kernel

theorem tailValue89 : tail V89 = (-13196571604945123280733600) := by
  unfold tail
  rw [tailValue89Part0, tailValue89Part1, tailValue89Part2, tailValue89Part3, tailValue89Part4]
  decide +kernel

end Erdos23Certificate87To88Core
