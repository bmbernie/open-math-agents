import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded55 : Array Nat := #[0xe, 0x31, 0xc1, 0x1, 0x2, 0x2, 0x4, 0x4]
def V55 : Matrix 8 := fromRows 8 padded55

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue55Part0 : tail0 V55 = (228517453157106011199340800) := by
  decide +kernel

theorem tailValue55Part1 : tail1 V55 = (-239114253420978014994854400) := by
  decide +kernel

theorem tailValue55Part2 : tail2 V55 = (-8216048658807936035251200) := by
  decide +kernel

theorem tailValue55Part3 : tail3 V55 = (52187039377738502361292800) := by
  decide +kernel

theorem tailValue55Part4 : tail4 V55 = (0) := by
  decide +kernel

theorem tailValue55 : tail V55 = (33374190455058562530528000) := by
  unfold tail
  rw [tailValue55Part0, tailValue55Part1, tailValue55Part2, tailValue55Part3, tailValue55Part4]
  decide +kernel

end Erdos23Certificate87To88Core
