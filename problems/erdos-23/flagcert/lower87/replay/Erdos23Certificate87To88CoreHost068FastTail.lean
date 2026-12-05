import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded68 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x22, 0x50, 0x20, 0x0]
def V68 : Matrix 8 := fromRows 8 padded68

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue68Part0 : tail0 V68 = (-173664327375730115823820800) := by
  decide +kernel

theorem tailValue68Part1 : tail1 V68 = (144600851177468546676048000) := by
  decide +kernel

theorem tailValue68Part2 : tail2 V68 = (-13132967547975736244784000) := by
  decide +kernel

theorem tailValue68Part3 : tail3 V68 = (-15026788920747091349088000) := by
  decide +kernel

theorem tailValue68Part4 : tail4 V68 = (0) := by
  decide +kernel

theorem tailValue68 : tail V68 = (-57223232666984396741644800) := by
  unfold tail
  rw [tailValue68Part0, tailValue68Part1, tailValue68Part2, tailValue68Part3, tailValue68Part4]
  decide +kernel

end Erdos23Certificate87To88Core
