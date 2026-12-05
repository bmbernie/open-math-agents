import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded37 : Array Nat := #[0x3e, 0x41, 0x1, 0x1, 0x1, 0x1, 0x2, 0x0]
def V37 : Matrix 8 := fromRows 8 padded37

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue37Part0 : tail0 V37 = (85083331081657686519398400) := by
  decide +kernel

theorem tailValue37Part1 : tail1 V37 = (-94195058659649535507033600) := by
  decide +kernel

theorem tailValue37Part2 : tail2 V37 = (-7442304049000383539040000) := by
  decide +kernel

theorem tailValue37Part3 : tail3 V37 = (0) := by
  decide +kernel

theorem tailValue37Part4 : tail4 V37 = (0) := by
  decide +kernel

theorem tailValue37 : tail V37 = (-16554031626992232526675200) := by
  unfold tail
  rw [tailValue37Part0, tailValue37Part1, tailValue37Part2, tailValue37Part3, tailValue37Part4]
  decide +kernel

end Erdos23Certificate87To88Core
