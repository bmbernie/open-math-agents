import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B132 : Matrix 8 := fromRows 8 #[0x26, 0x9, 0x11, 0x12, 0xc, 0x41, 0xa0, 0x40]
def tags132 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0xec, [0, 3, 4, 2, 1, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x4a3, [0, 1, 5, 6, 3, 2]), (0x4d, [0, 1, 3, 2, 5, 7]), (0x4a1, [0, 1, 6, 7, 3, 2]), (0x4a3, [0, 2, 5, 6, 4, 1]), (0x4d, [0, 2, 4, 1, 5, 7]), (0x4a1, [0, 2, 6, 7, 4, 1]), (0x456, [0, 6, 5, 7, 1, 2]), (0x4ac, [3, 5, 0, 1, 6, 4]), (0x56, [0, 3, 1, 4, 5, 7]), (0x4a1, [1, 3, 6, 7, 4, 0]), (0x4ac, [1, 6, 5, 0, 7, 3]), (0x56, [0, 6, 5, 7, 1, 4]), (0x4ac, [4, 5, 0, 2, 6, 3]), (0x56, [0, 4, 2, 3, 5, 7]), (0x4a1, [2, 4, 6, 7, 3, 0]), (0x56, [0, 6, 5, 7, 2, 3]), (0x4ac, [2, 6, 5, 0, 7, 4]), (0x4a1, [5, 6, 3, 4, 7, 0]), (0x4a1, [3, 4, 5, 6, 2, 1]), (0xd, [3, 4, 2, 1, 5, 7]), (0x4a1, [3, 4, 6, 7, 2, 1]), (0x4c, [6, 1, 3, 5, 7, 2]), (0x4c, [6, 2, 4, 5, 7, 1]), (0x454, [3, 6, 5, 7, 1, 4]), (0x454, [4, 6, 5, 7, 2, 3])]
theorem tagsOK132 : checkFootprintTags B132 6 tags132 = true := by decide +kernel
theorem labelsOK132 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags132 = true := by decide +kernel

theorem exact132_0 : taggedTail0 B132 tags132 = (0) := by
  decide +kernel

theorem exact132_1 : taggedTail1 B132 tags132 = (-56029621645218840477811200) := by
  decide +kernel

theorem exact132_2 : taggedTail2 B132 tags132 = (74505197131834046327049600) := by
  decide +kernel

theorem exact132_3 : taggedTail3 B132 tags132 = (2798823512894714518982400) := by
  decide +kernel

theorem exact132_4 : taggedTail4 B132 tags132 = (25226037415260041504256000) := by
  decide +kernel

theorem taggedValue132 : taggedTail B132 tags132 = (46500436414769961872476800) := by
  unfold taggedTail
  rw [exact132_0, exact132_1, exact132_2, exact132_3, exact132_4]
  decide +kernel

end Erdos23Certificate87To88Core
