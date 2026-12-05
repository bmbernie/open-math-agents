import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B155 : Matrix 8 := fromRows 8 #[0x6, 0x69, 0xb1, 0x12, 0xc, 0x6, 0x2, 0x4]
def tags155 : List (RootTag 8) := [(0xcec, [1, 2, 4, 3, 0, 5]), (0x4ec, [1, 2, 4, 3, 0, 6]), (0x4ec, [2, 1, 3, 4, 0, 7]), (0x45e, [1, 2, 0, 5, 3, 6]), (0x49e, [1, 2, 0, 5, 7, 3]), (0x456, [1, 2, 0, 7, 3, 6]), (0x49e, [1, 2, 0, 5, 4, 6]), (0x45e, [2, 1, 0, 5, 4, 7]), (0x456, [2, 1, 0, 6, 4, 7]), (0x49e, [1, 2, 0, 5, 7, 6]), (0x44d, [1, 3, 4, 0, 5, 6]), (0x4d, [1, 3, 4, 0, 5, 7]), (0x4d, [1, 3, 4, 0, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0xb, [1, 0, 5, 6, 4, 7]), (0x4d, [2, 4, 3, 0, 5, 6]), (0x44d, [2, 4, 3, 0, 5, 7]), (0x4d, [2, 4, 3, 0, 7, 6]), (0xb, [2, 0, 5, 7, 3, 6]), (0x4b, [2, 0, 4, 5, 7, 6]), (0x1, [3, 4, 0, 5, 6, 7]), (0x4ec, [1, 2, 4, 3, 5, 6]), (0x4ec, [2, 1, 3, 4, 5, 7]), (0x4ac, [1, 2, 4, 3, 7, 6]), (0x456, [1, 2, 5, 7, 3, 6]), (0x456, [2, 1, 5, 6, 4, 7]), (0x4d, [1, 3, 4, 5, 6, 7]), (0x4d, [2, 4, 3, 5, 7, 6])]
theorem tagsOK155 : checkFootprintTags B155 6 tags155 = true := by decide +kernel
theorem labelsOK155 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags155 = true := by decide +kernel

theorem exact155_0 : taggedTail0 B155 tags155 = (3503702474986058665036800) := by
  decide +kernel

theorem exact155_1 : taggedTail1 B155 tags155 = (-55260424034637670468569600) := by
  decide +kernel

theorem exact155_2 : taggedTail2 B155 tags155 = (76828400403550772698944000) := by
  decide +kernel

theorem exact155_3 : taggedTail3 B155 tags155 = (17831310934060222001568000) := by
  decide +kernel

theorem exact155_4 : taggedTail4 B155 tags155 = (-7391939529896944837401600) := by
  decide +kernel

theorem taggedValue155 : taggedTail B155 tags155 = (35511050248062438059577600) := by
  unfold taggedTail
  rw [exact155_0, exact155_1, exact155_2, exact155_3, exact155_4]
  decide +kernel

end Erdos23Certificate87To88Core
