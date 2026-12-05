import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded85 : Array Nat := #[0xc6, 0x9, 0x11, 0x22, 0x24, 0x18, 0x1, 0x1]
def V85 : Matrix 8 := fromRows 8 padded85

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue85Part0 : tail0 V85 = (-77688396534787058085350400) := by
  decide +kernel

theorem tailValue85Part1 : tail1 V85 = (3627382719589690083955200) := by
  decide +kernel

theorem tailValue85Part2 : tail2 V85 = (7495544181471225950515200) := by
  decide +kernel

theorem tailValue85Part3 : tail3 V85 = (29558646122551056813772800) := by
  decide +kernel

theorem tailValue85Part4 : tail4 V85 = (18519190575691464473894400) := by
  decide +kernel

theorem tailValue85 : tail V85 = (-18487632935483620763212800) := by
  unfold tail
  rw [tailValue85Part0, tailValue85Part1, tailValue85Part2, tailValue85Part3, tailValue85Part4]
  decide +kernel

end Erdos23Certificate87To88Core
