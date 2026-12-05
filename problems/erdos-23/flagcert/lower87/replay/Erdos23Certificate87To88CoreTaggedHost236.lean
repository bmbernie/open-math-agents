import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B236 : Matrix 8 := fromRows 8 #[0xb6, 0x9, 0x9, 0x86, 0x41, 0x41, 0x30, 0x9]
def tags236 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x4de, [0, 3, 1, 2, 7, 4]), (0xce2, [0, 3, 5, 6, 1, 2]), (0x4de, [0, 3, 1, 2, 7, 5]), (0xde, [0, 3, 1, 2, 7, 6]), (0x45e, [0, 6, 4, 5, 1, 2]), (0x44b, [0, 1, 2, 4, 5, 7]), (0x44d, [0, 4, 6, 1, 2, 7]), (0x44d, [0, 5, 6, 1, 2, 7]), (0xce2, [0, 6, 1, 3, 4, 5]), (0x45e, [0, 3, 1, 7, 4, 5]), (0xce2, [0, 3, 4, 6, 1, 7]), (0xce2, [0, 3, 5, 6, 1, 7]), (0x45e, [0, 6, 4, 5, 1, 7]), (0xce2, [0, 6, 2, 3, 4, 5]), (0x45e, [0, 3, 2, 7, 4, 5]), (0xce2, [0, 3, 4, 6, 2, 7]), (0xce2, [0, 3, 5, 6, 2, 7]), (0x45e, [0, 6, 4, 5, 2, 7]), (0xce2, [0, 6, 7, 3, 4, 5]), (0x454, [3, 6, 4, 5, 1, 2]), (0xb, [3, 1, 2, 7, 4, 5]), (0x44c, [3, 4, 6, 1, 2, 7]), (0x44c, [3, 5, 6, 1, 2, 7]), (0x3, [6, 4, 5, 1, 2, 7]), (0x454, [3, 6, 4, 5, 1, 7]), (0x454, [3, 6, 4, 5, 2, 7])]
theorem tagsOK236 : checkFootprintTags B236 6 tags236 = true := by decide +kernel
theorem labelsOK236 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags236 = true := by decide +kernel

theorem exact236_0 : taggedTail0 B236 tags236 = (-18460041228116048673129600) := by
  decide +kernel

theorem exact236_1 : taggedTail1 B236 tags236 = (0) := by
  decide +kernel

theorem exact236_2 : taggedTail2 B236 tags236 = (-4213620028675788441062400) := by
  decide +kernel

theorem exact236_3 : taggedTail3 B236 tags236 = (103130823515343451823030400) := by
  decide +kernel

theorem exact236_4 : taggedTail4 B236 tags236 = (90925568229366515574777600) := by
  decide +kernel

theorem taggedValue236 : taggedTail B236 tags236 = (171382730487918130283616000) := by
  unfold taggedTail
  rw [exact236_0, exact236_1, exact236_2, exact236_3, exact236_4]
  decide +kernel

end Erdos23Certificate87To88Core
