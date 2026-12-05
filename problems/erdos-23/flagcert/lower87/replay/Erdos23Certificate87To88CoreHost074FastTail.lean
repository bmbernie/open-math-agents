import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded74 : Array Nat := #[0x6, 0x9, 0x11, 0x22, 0x44, 0x8, 0x10, 0x0]
def V74 : Matrix 8 := fromRows 8 padded74

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue74Part0 : tail0 V74 = (-78853369966092409888224000) := by
  decide +kernel

theorem tailValue74Part1 : tail1 V74 = (46807148588677391151129600) := by
  decide +kernel

theorem tailValue74Part2 : tail2 V74 = (-9437709902989949222932800) := by
  decide +kernel

theorem tailValue74Part3 : tail3 V74 = (1300424610763692127756800) := by
  decide +kernel

theorem tailValue74Part4 : tail4 V74 = (0) := by
  decide +kernel

theorem tailValue74 : tail V74 = (-40183506669641275832270400) := by
  unfold tail
  rw [tailValue74Part0, tailValue74Part1, tailValue74Part2, tailValue74Part3, tailValue74Part4]
  decide +kernel

end Erdos23Certificate87To88Core
