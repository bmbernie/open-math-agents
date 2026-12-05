import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded39 : Array Nat := #[0x3e, 0x41, 0x81, 0x1, 0x1, 0x1, 0x2, 0x4]
def V39 : Matrix 8 := fromRows 8 padded39

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue39Part0 : tail0 V39 = (38565630610843992455116800) := by
  decide +kernel

theorem tailValue39Part1 : tail1 V39 = (-144150625396344065008291200) := by
  decide +kernel

theorem tailValue39Part2 : tail2 V39 = (38125853363196496225843200) := by
  decide +kernel

theorem tailValue39Part3 : tail3 V39 = (73663767805955681106777600) := by
  decide +kernel

theorem tailValue39Part4 : tail4 V39 = (0) := by
  decide +kernel

theorem tailValue39 : tail V39 = (6204626383652104779446400) := by
  unfold tail
  rw [tailValue39Part0, tailValue39Part1, tailValue39Part2, tailValue39Part3, tailValue39Part4]
  decide +kernel

end Erdos23Certificate87To88Core
