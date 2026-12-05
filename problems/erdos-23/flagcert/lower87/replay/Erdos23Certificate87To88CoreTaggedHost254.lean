import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B254 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0xe1, 0x10, 0x10, 0x10]
def tags254 : List (RootTag 8) := [(0xce2, [0, 3, 4, 5, 1, 2]), (0xce2, [0, 3, 4, 6, 1, 2]), (0xce2, [0, 3, 4, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 5, 6]), (0x1e, [0, 3, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x455, [0, 4, 5, 6, 1, 2]), (0x455, [0, 4, 5, 7, 1, 2]), (0x455, [0, 4, 6, 7, 1, 2]), (0x3, [0, 1, 2, 5, 6, 7]), (0x456, [4, 1, 0, 3, 5, 6]), (0x456, [4, 1, 0, 3, 5, 7]), (0x456, [4, 1, 0, 3, 6, 7]), (0x3, [1, 0, 3, 5, 6, 7]), (0x44d, [4, 0, 1, 5, 6, 7]), (0x456, [4, 2, 0, 3, 5, 6]), (0x456, [4, 2, 0, 3, 5, 7]), (0x456, [4, 2, 0, 3, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x44d, [4, 0, 2, 5, 6, 7]), (0x4b, [4, 0, 5, 6, 7, 3]), (0x454, [3, 4, 5, 6, 1, 2]), (0x454, [3, 4, 5, 7, 1, 2]), (0x454, [3, 4, 6, 7, 1, 2]), (0x3, [3, 1, 2, 5, 6, 7]), (0xb, [4, 5, 6, 7, 1, 2]), (0x44c, [4, 1, 3, 5, 6, 7]), (0x44c, [4, 2, 3, 5, 6, 7])]
theorem tagsOK254 : checkFootprintTags B254 6 tags254 = true := by decide +kernel
theorem labelsOK254 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags254 = true := by decide +kernel

theorem exact254_0 : taggedTail0 B254 tags254 = (6555128768050557844540800) := by
  decide +kernel

theorem exact254_1 : taggedTail1 B254 tags254 = (55637906561588935791331200) := by
  decide +kernel

theorem exact254_2 : taggedTail2 B254 tags254 = (-44600292346296974865782400) := by
  decide +kernel

theorem exact254_3 : taggedTail3 B254 tags254 = (0) := by
  decide +kernel

theorem exact254_4 : taggedTail4 B254 tags254 = (35979300185613532939526400) := by
  decide +kernel

theorem taggedValue254 : taggedTail B254 tags254 = (53572043168956051709616000) := by
  unfold taggedTail
  rw [exact254_0, exact254_1, exact254_2, exact254_3, exact254_4]
  decide +kernel

end Erdos23Certificate87To88Core
