import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B247 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x26, 0x1, 0x8, 0x0, 0x0]
def tags247 : List (RootTag 8) := [(0x49e, [0, 3, 1, 2, 5, 4]), (0x5e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [3, 0, 1, 2, 5, 6]), (0x5e, [3, 0, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0xb, [0, 1, 2, 4, 5, 6]), (0xb, [0, 1, 2, 4, 5, 7]), (0xb, [0, 1, 2, 4, 6, 7]), (0x3, [0, 1, 2, 5, 6, 7]), (0x56, [0, 3, 1, 5, 4, 6]), (0x56, [0, 3, 1, 5, 4, 7]), (0xd, [0, 1, 3, 4, 6, 7]), (0xd, [1, 3, 5, 0, 6, 7]), (0x3, [0, 1, 4, 5, 6, 7]), (0x56, [0, 3, 2, 5, 4, 6]), (0x56, [0, 3, 2, 5, 4, 7]), (0xd, [0, 2, 3, 4, 6, 7]), (0xd, [2, 3, 5, 0, 6, 7]), (0x3, [0, 2, 4, 5, 6, 7]), (0xc, [0, 3, 5, 4, 6, 7]), (0xb, [3, 1, 2, 5, 4, 6]), (0xb, [3, 1, 2, 5, 4, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0xb, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x3, [3, 1, 5, 4, 6, 7]), (0x3, [3, 2, 5, 4, 6, 7])]
theorem tagsOK247 : checkFootprintTags B247 6 tags247 = true := by decide +kernel
theorem labelsOK247 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags247 = true := by decide +kernel

theorem exact247_0 : taggedTail0 B247 tags247 = (-32408382917881208902963200) := by
  decide +kernel

theorem exact247_1 : taggedTail1 B247 tags247 = (90581777932488609211142400) := by
  decide +kernel

theorem exact247_2 : taggedTail2 B247 tags247 = (0) := by
  decide +kernel

theorem exact247_3 : taggedTail3 B247 tags247 = (8696034897408000000000000) := by
  decide +kernel

theorem exact247_4 : taggedTail4 B247 tags247 = (0) := by
  decide +kernel

theorem taggedValue247 : taggedTail B247 tags247 = (66869429912015400308179200) := by
  unfold taggedTail
  rw [exact247_0, exact247_1, exact247_2, exact247_3, exact247_4]
  decide +kernel

end Erdos23Certificate87To88Core
