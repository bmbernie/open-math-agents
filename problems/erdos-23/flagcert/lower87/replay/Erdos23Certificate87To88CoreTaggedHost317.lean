import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B317 : Matrix 8 := fromRows 8 #[0x6, 0xf9, 0x19, 0x6, 0x6, 0x2, 0x2, 0x2]
def tags317 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0x4de, [1, 2, 0, 3, 4, 7]), (0x45e, [1, 2, 0, 3, 5, 6]), (0x45e, [1, 2, 0, 3, 5, 7]), (0x45e, [1, 2, 0, 3, 6, 7]), (0x45e, [1, 2, 0, 4, 5, 6]), (0x45e, [1, 2, 0, 4, 5, 7]), (0x45e, [1, 2, 0, 4, 6, 7]), (0x44d, [1, 0, 2, 5, 6, 7]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x44b, [1, 0, 3, 4, 5, 7]), (0x44b, [1, 0, 3, 4, 6, 7]), (0x44b, [1, 0, 3, 5, 6, 7]), (0x44b, [1, 0, 4, 5, 6, 7]), (0xb, [2, 0, 3, 4, 5, 6]), (0xb, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x3, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x45e, [1, 2, 3, 4, 5, 6]), (0x45e, [1, 2, 3, 4, 5, 7]), (0x45e, [1, 2, 3, 4, 6, 7]), (0x44d, [1, 3, 2, 5, 6, 7]), (0x44d, [1, 4, 2, 5, 6, 7]), (0x44b, [1, 3, 4, 5, 6, 7]), (0x3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK317 : checkFootprintTags B317 6 tags317 = true := by decide +kernel
theorem labelsOK317 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags317 = true := by decide +kernel

theorem exact317_0 : taggedTail0 B317 tags317 = (155102873665846260062304000) := by
  decide +kernel

theorem exact317_1 : taggedTail1 B317 tags317 = (0) := by
  decide +kernel

theorem exact317_2 : taggedTail2 B317 tags317 = (-122510213971616941583040000) := by
  decide +kernel

theorem exact317_3 : taggedTail3 B317 tags317 = (126976327018762755027427200) := by
  decide +kernel

theorem exact317_4 : taggedTail4 B317 tags317 = (0) := by
  decide +kernel

theorem taggedValue317 : taggedTail B317 tags317 = (159568986712992073506691200) := by
  unfold taggedTail
  rw [exact317_0, exact317_1, exact317_2, exact317_3, exact317_4]
  decide +kernel

end Erdos23Certificate87To88Core
