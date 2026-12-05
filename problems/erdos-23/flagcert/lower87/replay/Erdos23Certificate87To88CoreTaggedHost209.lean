import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B209 : Matrix 8 := fromRows 8 #[0x6, 0x9, 0x9, 0x6, 0x60, 0x90, 0x10, 0x20]
def tags209 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0xce0, [0, 3, 4, 6, 1, 2]), (0x1e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0xce0, [0, 3, 5, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x454, [0, 4, 5, 6, 1, 2]), (0x454, [0, 5, 4, 7, 1, 2]), (0x4c, [0, 4, 6, 1, 2, 7]), (0x4c, [0, 5, 7, 1, 2, 6]), (0x454, [1, 4, 5, 6, 0, 3]), (0x454, [1, 5, 4, 7, 0, 3]), (0x4c, [1, 4, 6, 0, 3, 7]), (0x4c, [1, 5, 7, 0, 3, 6]), (0x4a1, [4, 5, 0, 1, 7, 6]), (0x454, [2, 4, 5, 6, 0, 3]), (0x454, [2, 5, 4, 7, 0, 3]), (0x4c, [2, 4, 6, 0, 3, 7]), (0x4c, [2, 5, 7, 0, 3, 6]), (0x4a1, [4, 5, 0, 2, 7, 6]), (0xd, [4, 5, 7, 6, 0, 3]), (0x454, [3, 4, 5, 6, 1, 2]), (0x454, [3, 5, 4, 7, 1, 2]), (0x4c, [3, 4, 6, 1, 2, 7]), (0x4c, [3, 5, 7, 1, 2, 6]), (0xd, [4, 5, 7, 6, 1, 2]), (0x4a1, [4, 5, 1, 3, 7, 6]), (0x4a1, [4, 5, 2, 3, 7, 6])]
theorem tagsOK209 : checkFootprintTags B209 6 tags209 = true := by decide +kernel
theorem labelsOK209 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags209 = true := by decide +kernel

theorem exact209_0 : taggedTail0 B209 tags209 = (0) := by
  decide +kernel

theorem exact209_1 : taggedTail1 B209 tags209 = (-100584830538888369685689600) := by
  decide +kernel

theorem exact209_2 : taggedTail2 B209 tags209 = (-23585973096502137847680000) := by
  decide +kernel

theorem exact209_3 : taggedTail3 B209 tags209 = (138359063471267593919232000) := by
  decide +kernel

theorem exact209_4 : taggedTail4 B209 tags209 = (-70165765186090433399808000) := by
  decide +kernel

theorem taggedValue209 : taggedTail B209 tags209 = (-55977505350213347013945600) := by
  unfold taggedTail
  rw [exact209_0, exact209_1, exact209_2, exact209_3, exact209_4]
  decide +kernel

end Erdos23Certificate87To88Core
