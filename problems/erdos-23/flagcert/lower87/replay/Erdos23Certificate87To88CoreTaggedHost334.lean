import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B334 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0xb9, 0x6, 0x6, 0x6, 0x2, 0x4]
def tags334 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0x4de, [2, 1, 0, 3, 4, 7]), (0x4de, [1, 2, 0, 3, 5, 6]), (0x4de, [2, 1, 0, 3, 5, 7]), (0x49e, [1, 2, 0, 3, 7, 6]), (0x4de, [1, 2, 0, 4, 5, 6]), (0x4de, [2, 1, 0, 4, 5, 7]), (0x49e, [1, 2, 0, 4, 7, 6]), (0x49e, [1, 2, 0, 5, 7, 6]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 4, 5, 6, 7]), (0x4b, [2, 0, 3, 4, 5, 6]), (0x44b, [2, 0, 3, 4, 5, 7]), (0x4b, [2, 0, 3, 4, 7, 6]), (0x4b, [2, 0, 3, 5, 7, 6]), (0x4b, [2, 0, 4, 5, 7, 6]), (0x0, [0, 3, 4, 5, 6, 7]), (0x4de, [1, 2, 3, 4, 5, 6]), (0x4de, [2, 1, 3, 4, 5, 7]), (0x49e, [1, 2, 3, 4, 7, 6]), (0x49e, [1, 2, 3, 5, 7, 6]), (0x49e, [1, 2, 4, 5, 7, 6]), (0x4b, [1, 3, 4, 5, 6, 7]), (0x4b, [2, 3, 4, 5, 7, 6])]
theorem tagsOK334 : checkFootprintTags B334 6 tags334 = true := by decide +kernel
theorem labelsOK334 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags334 = true := by decide +kernel

theorem exact334_0 : taggedTail0 B334 tags334 = (0) := by
  decide +kernel

theorem exact334_1 : taggedTail1 B334 tags334 = (-158886901912529349694944000) := by
  decide +kernel

theorem exact334_2 : taggedTail2 B334 tags334 = (-30001248995413794439680000) := by
  decide +kernel

theorem exact334_3 : taggedTail3 B334 tags334 = (292223983932199112746521600) := by
  decide +kernel

theorem exact334_4 : taggedTail4 B334 tags334 = (-6256025812512000000000000) := by
  decide +kernel

theorem taggedValue334 : taggedTail B334 tags334 = (97079807211743968611897600) := by
  unfold taggedTail
  rw [exact334_0, exact334_1, exact334_2, exact334_3, exact334_4]
  decide +kernel

end Erdos23Certificate87To88Core
