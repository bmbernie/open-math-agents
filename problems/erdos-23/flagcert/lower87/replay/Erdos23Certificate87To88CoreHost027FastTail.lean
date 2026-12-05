import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded27 : Array Nat := #[0x12, 0x21, 0x8, 0x4, 0x41, 0x2, 0x10, 0x0]
def V27 : Matrix 8 := fromRows 8 padded27

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue27Part0 : tail0 V27 = (-178087890603536588164089600) := by
  decide +kernel

theorem tailValue27Part1 : tail1 V27 = (162458944992107102907763200) := by
  decide +kernel

theorem tailValue27Part2 : tail2 V27 = (0) := by
  decide +kernel

theorem tailValue27Part3 : tail3 V27 = (-768908244942201840916800) := by
  decide +kernel

theorem tailValue27Part4 : tail4 V27 = (0) := by
  decide +kernel

theorem tailValue27 : tail V27 = (-16397853856371687097243200) := by
  unfold tail
  rw [tailValue27Part0, tailValue27Part1, tailValue27Part2, tailValue27Part3, tailValue27Part4]
  decide +kernel

end Erdos23Certificate87To88Core
