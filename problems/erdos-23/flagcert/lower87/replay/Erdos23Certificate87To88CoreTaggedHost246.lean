import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B246 : Matrix 8 := fromRows 8 #[0x16, 0x29, 0x9, 0x6, 0x41, 0x2, 0x90, 0x40]
def tags246 : List (RootTag 8) := [(0x4ad, [0, 1, 3, 2, 5, 4]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [1, 2, 0, 3, 5, 6]), (0x5e, [1, 2, 0, 3, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x4a3, [0, 1, 4, 6, 5, 2]), (0x4d, [0, 1, 5, 2, 4, 7]), (0x456, [0, 6, 4, 7, 1, 2]), (0x4a1, [0, 1, 6, 7, 5, 2]), (0x456, [1, 4, 0, 6, 3, 5]), (0x4d, [1, 0, 4, 3, 5, 7]), (0x4ac, [1, 6, 4, 0, 7, 3]), (0x44c, [1, 6, 7, 0, 3, 5]), (0x4ac, [1, 6, 4, 0, 7, 5]), (0x56, [2, 4, 0, 6, 3, 5]), (0xd, [0, 2, 3, 4, 5, 7]), (0x4ac, [2, 6, 4, 0, 7, 3]), (0x4c, [2, 6, 7, 0, 3, 5]), (0x56, [0, 6, 4, 7, 2, 5]), (0xd, [4, 6, 7, 0, 3, 5]), (0x4a1, [1, 3, 4, 6, 2, 5]), (0xd, [1, 3, 2, 5, 4, 7]), (0x454, [3, 6, 4, 7, 1, 2]), (0x4a1, [1, 3, 6, 7, 2, 5]), (0x4c, [6, 1, 5, 4, 7, 2]), (0x454, [1, 6, 4, 7, 3, 5]), (0x4c, [6, 2, 3, 4, 7, 5])]
theorem tagsOK246 : checkFootprintTags B246 6 tags246 = true := by decide +kernel
theorem labelsOK246 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags246 = true := by decide +kernel

theorem exact246_0 : taggedTail0 B246 tags246 = (0) := by
  decide +kernel

theorem exact246_1 : taggedTail1 B246 tags246 = (-18223999585712407759536000) := by
  decide +kernel

theorem exact246_2 : taggedTail2 B246 tags246 = (-23981144414561794998292800) := by
  decide +kernel

theorem exact246_3 : taggedTail3 B246 tags246 = (52302361518173582078515200) := by
  decide +kernel

theorem exact246_4 : taggedTail4 B246 tags246 = (-7390792199039873782608000) := by
  decide +kernel

theorem taggedValue246 : taggedTail B246 tags246 = (2706425318859505538078400) := by
  unfold taggedTail
  rw [exact246_0, exact246_1, exact246_2, exact246_3, exact246_4]
  decide +kernel

end Erdos23Certificate87To88Core
