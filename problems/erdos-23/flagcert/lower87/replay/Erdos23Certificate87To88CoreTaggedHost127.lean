import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B127 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0x61, 0x90, 0x90, 0x60]
def tags127 : List (RootTag 8) := [(0xce2, [0, 3, 4, 5, 1, 2]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0xce0, [0, 3, 5, 7, 1, 2]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x455, [0, 4, 5, 6, 1, 2]), (0x456, [0, 5, 4, 7, 1, 2]), (0x456, [0, 6, 4, 7, 1, 2]), (0x454, [0, 7, 5, 6, 1, 2]), (0x456, [4, 1, 0, 3, 5, 6]), (0x4ac, [1, 5, 4, 0, 7, 3]), (0x4ac, [1, 6, 4, 0, 7, 3]), (0x454, [1, 7, 5, 6, 0, 3]), (0xce2, [4, 7, 0, 1, 5, 6]), (0x456, [4, 2, 0, 3, 5, 6]), (0x4ac, [2, 5, 4, 0, 7, 3]), (0x4ac, [2, 6, 4, 0, 7, 3]), (0x454, [2, 7, 5, 6, 0, 3]), (0xce2, [4, 7, 0, 2, 5, 6]), (0x5e, [4, 7, 5, 6, 0, 3]), (0x454, [3, 4, 5, 6, 1, 2]), (0x454, [3, 5, 4, 7, 1, 2]), (0x454, [3, 6, 4, 7, 1, 2]), (0x454, [3, 7, 5, 6, 1, 2]), (0x1e, [4, 7, 5, 6, 1, 2]), (0xce0, [4, 7, 1, 3, 5, 6]), (0xce0, [4, 7, 2, 3, 5, 6])]
theorem tagsOK127 : checkFootprintTags B127 6 tags127 = true := by decide +kernel
theorem labelsOK127 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags127 = true := by decide +kernel

theorem exact127_0 : taggedTail0 B127 tags127 = (0) := by
  decide +kernel

theorem exact127_1 : taggedTail1 B127 tags127 = (753791539846266211334400) := by
  decide +kernel

theorem exact127_2 : taggedTail2 B127 tags127 = (101794249183588357509907200) := by
  decide +kernel

theorem exact127_3 : taggedTail3 B127 tags127 = (-27852858274599864579686400) := by
  decide +kernel

theorem exact127_4 : taggedTail4 B127 tags127 = (-265113188655985788380928000) := by
  decide +kernel

theorem taggedValue127 : taggedTail B127 tags127 = (-190418006207151029239372800) := by
  unfold taggedTail
  rw [exact127_0, exact127_1, exact127_2, exact127_3, exact127_4]
  decide +kernel

end Erdos23Certificate87To88Core
