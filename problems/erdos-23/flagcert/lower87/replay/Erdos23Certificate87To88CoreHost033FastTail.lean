import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded33 : Array Nat := #[0x3e, 0x1, 0x1, 0x1, 0x1, 0x1, 0x0, 0x0]
def V33 : Matrix 8 := fromRows 8 padded33

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue33Part0 : tail0 V33 = (362508576337641119110272000) := by
  decide +kernel

theorem tailValue33Part1 : tail1 V33 = (-126843273611967426421824000) := by
  decide +kernel

theorem tailValue33Part2 : tail2 V33 = (61217540614417141728000000) := by
  decide +kernel

theorem tailValue33Part3 : tail3 V33 = (0) := by
  decide +kernel

theorem tailValue33Part4 : tail4 V33 = (0) := by
  decide +kernel

theorem tailValue33 : tail V33 = (296882843340090834416448000) := by
  unfold tail
  rw [tailValue33Part0, tailValue33Part1, tailValue33Part2, tailValue33Part3, tailValue33Part4]
  decide +kernel

end Erdos23Certificate87To88Core
