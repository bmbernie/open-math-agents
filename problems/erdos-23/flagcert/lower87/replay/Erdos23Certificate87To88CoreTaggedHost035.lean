import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B35 : Matrix 8 := fromRows 8 #[0xfe, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1, 0x1]
def tags35 : List (RootTag 8) := [(0x44b, [0, 1, 2, 3, 4, 5]), (0x44b, [0, 1, 2, 3, 4, 6]), (0x44b, [0, 1, 2, 3, 4, 7]), (0x44b, [0, 1, 2, 3, 5, 6]), (0x44b, [0, 1, 2, 3, 5, 7]), (0x44b, [0, 1, 2, 3, 6, 7]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x44b, [0, 1, 2, 4, 5, 7]), (0x44b, [0, 1, 2, 4, 6, 7]), (0x44b, [0, 1, 2, 5, 6, 7]), (0x44b, [0, 1, 3, 4, 5, 6]), (0x44b, [0, 1, 3, 4, 5, 7]), (0x44b, [0, 1, 3, 4, 6, 7]), (0x44b, [0, 1, 3, 5, 6, 7]), (0x44b, [0, 1, 4, 5, 6, 7]), (0x44b, [0, 2, 3, 4, 5, 6]), (0x44b, [0, 2, 3, 4, 5, 7]), (0x44b, [0, 2, 3, 4, 6, 7]), (0x44b, [0, 2, 3, 5, 6, 7]), (0x44b, [0, 2, 4, 5, 6, 7]), (0x44b, [0, 3, 4, 5, 6, 7]), (0x0, [1, 2, 3, 4, 5, 6]), (0x0, [1, 2, 3, 4, 5, 7]), (0x0, [1, 2, 3, 4, 6, 7]), (0x0, [1, 2, 3, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x0, [1, 3, 4, 5, 6, 7]), (0x0, [2, 3, 4, 5, 6, 7])]
theorem tagsOK35 : checkFootprintTags B35 6 tags35 = true := by decide +kernel
theorem labelsOK35 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags35 = true := by decide +kernel

theorem exact35_0 : taggedTail0 B35 tags35 = (0) := by
  decide +kernel

theorem exact35_1 : taggedTail1 B35 tags35 = (0) := by
  decide +kernel

theorem exact35_2 : taggedTail2 B35 tags35 = (897087419901460933200115200) := by
  decide +kernel

theorem exact35_3 : taggedTail3 B35 tags35 = (0) := by
  decide +kernel

theorem exact35_4 : taggedTail4 B35 tags35 = (0) := by
  decide +kernel

theorem taggedValue35 : taggedTail B35 tags35 = (897087419901460933200115200) := by
  unfold taggedTail
  rw [exact35_0, exact35_1, exact35_2, exact35_3, exact35_4]
  decide +kernel

end Erdos23Certificate87To88Core
