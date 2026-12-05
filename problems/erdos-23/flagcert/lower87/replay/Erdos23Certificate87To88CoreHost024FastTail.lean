import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded24 : Array Nat := #[0x12, 0x21, 0x48, 0x4, 0x1, 0x2, 0x4, 0x0]
def V24 : Matrix 8 := fromRows 8 padded24

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue24Part0 : tail0 V24 = (41374791820112790438835200) := by
  decide +kernel

theorem tailValue24Part1 : tail1 V24 = (-112422129607548754774387200) := by
  decide +kernel

theorem tailValue24Part2 : tail2 V24 = (-2418106991460842997734400) := by
  decide +kernel

theorem tailValue24Part3 : tail3 V24 = (9150304901124541160736000) := by
  decide +kernel

theorem tailValue24Part4 : tail4 V24 = (0) := by
  decide +kernel

theorem tailValue24 : tail V24 = (-64315139877772266172550400) := by
  unfold tail
  rw [tailValue24Part0, tailValue24Part1, tailValue24Part2, tailValue24Part3, tailValue24Part4]
  decide +kernel

end Erdos23Certificate87To88Core
