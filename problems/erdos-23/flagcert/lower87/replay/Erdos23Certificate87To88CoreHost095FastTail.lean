import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded95 : Array Nat := #[0x6, 0xc9, 0xd1, 0x22, 0x24, 0x18, 0x6, 0x6]
def V95 : Matrix 8 := fromRows 8 padded95

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue95Part0 : tail0 V95 = (-32743011257629459338297600) := by
  decide +kernel

theorem tailValue95Part1 : tail1 V95 = (656939381501430281548800) := by
  decide +kernel

theorem tailValue95Part2 : tail2 V95 = (-46618987742537680934956800) := by
  decide +kernel

theorem tailValue95Part3 : tail3 V95 = (-17275857972222168229939200) := by
  decide +kernel

theorem tailValue95Part4 : tail4 V95 = (184923861906218553464774400) := by
  decide +kernel

theorem tailValue95 : tail V95 = (88942944315330675243129600) := by
  unfold tail
  rw [tailValue95Part0, tailValue95Part1, tailValue95Part2, tailValue95Part3, tailValue95Part4]
  decide +kernel

end Erdos23Certificate87To88Core
