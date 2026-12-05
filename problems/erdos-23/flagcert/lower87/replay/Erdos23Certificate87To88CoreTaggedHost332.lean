import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B332 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x39, 0x6, 0x6, 0x6, 0x2, 0x0]
def tags332 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x4de, [1, 2, 0, 3, 5, 6]), (0xde, [1, 2, 0, 3, 5, 7]), (0x5e, [1, 2, 0, 3, 6, 7]), (0x4de, [1, 2, 0, 4, 5, 6]), (0xde, [1, 2, 0, 4, 5, 7]), (0x5e, [1, 2, 0, 4, 6, 7]), (0x5e, [1, 2, 0, 5, 6, 7]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 4, 5, 6, 7]), (0x4b, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0xb, [2, 0, 3, 5, 6, 7]), (0xb, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x4de, [1, 2, 3, 4, 5, 6]), (0xde, [1, 2, 3, 4, 5, 7]), (0x5e, [1, 2, 3, 4, 6, 7]), (0x5e, [1, 2, 3, 5, 6, 7]), (0x5e, [1, 2, 4, 5, 6, 7]), (0x4b, [1, 3, 4, 5, 6, 7]), (0xb, [2, 3, 4, 5, 6, 7])]
theorem tagsOK332 : checkFootprintTags B332 6 tags332 = true := by decide +kernel
theorem labelsOK332 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags332 = true := by decide +kernel

theorem exact332_0 : taggedTail0 B332 tags332 = (-6335108665137709697088000) := by
  decide +kernel

theorem exact332_1 : taggedTail1 B332 tags332 = (38153869424881863789571200) := by
  decide +kernel

theorem exact332_2 : taggedTail2 B332 tags332 = (3548498567377079604211200) := by
  decide +kernel

theorem exact332_3 : taggedTail3 B332 tags332 = (11176113954652231531968000) := by
  decide +kernel

theorem exact332_4 : taggedTail4 B332 tags332 = (-6663656840976000000000000) := by
  decide +kernel

theorem taggedValue332 : taggedTail B332 tags332 = (39879716440797465228662400) := by
  unfold taggedTail
  rw [exact332_0, exact332_1, exact332_2, exact332_3, exact332_4]
  decide +kernel

end Erdos23Certificate87To88Core
