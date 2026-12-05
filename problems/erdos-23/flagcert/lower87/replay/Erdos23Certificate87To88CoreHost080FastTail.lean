import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded80 : Array Nat := #[0x6, 0x89, 0x91, 0x22, 0x44, 0x48, 0x30, 0x6]
def V80 : Matrix 8 := fromRows 8 padded80

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue80Part0 : tail0 V80 = (0) := by
  decide +kernel

theorem tailValue80Part1 : tail1 V80 = (-6344903067214524349305600) := by
  decide +kernel

theorem tailValue80Part2 : tail2 V80 = (14066081477851636568457600) := by
  decide +kernel

theorem tailValue80Part3 : tail3 V80 = (27691343149960375657401600) := by
  decide +kernel

theorem tailValue80Part4 : tail4 V80 = (-64367355683919676289817600) := by
  decide +kernel

theorem tailValue80 : tail V80 = (-28954834123322188413264000) := by
  unfold tail
  rw [tailValue80Part0, tailValue80Part1, tailValue80Part2, tailValue80Part3, tailValue80Part4]
  decide +kernel

end Erdos23Certificate87To88Core
