import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B113 : Matrix 8 := fromRows 8 #[0x86, 0x9, 0x11, 0x12, 0xc, 0x40, 0x20, 0x1]
def tags113 : List (RootTag 8) := [(0xec, [0, 3, 4, 2, 1, 5]), (0xec, [0, 3, 4, 2, 1, 6]), (0x4ec, [0, 3, 4, 2, 1, 7]), (0x4a1, [0, 1, 5, 6, 3, 2]), (0x4d, [0, 1, 3, 2, 7, 5]), (0x4d, [0, 1, 3, 2, 7, 6]), (0x4a1, [0, 2, 5, 6, 4, 1]), (0x4d, [0, 2, 4, 1, 7, 5]), (0x4d, [0, 2, 4, 1, 7, 6]), (0x44c, [0, 5, 6, 1, 2, 7]), (0x4a1, [1, 3, 5, 6, 4, 0]), (0x56, [0, 3, 1, 4, 7, 5]), (0x56, [0, 3, 1, 4, 7, 6]), (0x4a1, [0, 1, 5, 6, 3, 7]), (0x4c, [0, 5, 6, 1, 7, 4]), (0x4a1, [2, 4, 5, 6, 3, 0]), (0x56, [0, 4, 2, 3, 7, 5]), (0x56, [0, 4, 2, 3, 7, 6]), (0x4c, [0, 5, 6, 2, 7, 3]), (0x4a1, [0, 2, 5, 6, 4, 7]), (0x4a0, [0, 3, 5, 6, 4, 7]), (0x4a1, [3, 4, 5, 6, 2, 1]), (0xd, [3, 4, 2, 1, 5, 7]), (0xd, [3, 4, 2, 1, 6, 7]), (0xc, [1, 5, 6, 3, 2, 7]), (0xc, [2, 5, 6, 4, 1, 7]), (0x4c, [3, 5, 6, 1, 4, 7]), (0x4c, [4, 5, 6, 2, 3, 7])]
theorem tagsOK113 : checkFootprintTags B113 6 tags113 = true := by decide +kernel
theorem labelsOK113 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags113 = true := by decide +kernel

theorem exact113_0 : taggedTail0 B113 tags113 = (0) := by
  decide +kernel

theorem exact113_1 : taggedTail1 B113 tags113 = (-161851280881719091596710400) := by
  decide +kernel

theorem exact113_2 : taggedTail2 B113 tags113 = (102134471519874414973132800) := by
  decide +kernel

theorem exact113_3 : taggedTail3 B113 tags113 = (49898711911973158195824000) := by
  decide +kernel

theorem exact113_4 : taggedTail4 B113 tags113 = (51707206198351257214464000) := by
  decide +kernel

theorem taggedValue113 : taggedTail B113 tags113 = (41889108748479738786710400) := by
  unfold taggedTail
  rw [exact113_0, exact113_1, exact113_2, exact113_3, exact113_4]
  decide +kernel

end Erdos23Certificate87To88Core
