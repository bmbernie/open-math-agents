import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B120 : Matrix 8 := fromRows 8 #[0x66, 0x9, 0x11, 0x12, 0xc, 0x81, 0x1, 0x20]
def tags120 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [0, 3, 4, 2, 1, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x44d, [0, 1, 3, 2, 5, 6]), (0x4a3, [0, 1, 5, 7, 3, 2]), (0x4d, [0, 1, 3, 2, 6, 7]), (0x44d, [0, 2, 4, 1, 5, 6]), (0x4a3, [0, 2, 5, 7, 4, 1]), (0x4d, [0, 2, 4, 1, 6, 7]), (0x44d, [0, 5, 7, 1, 2, 6]), (0x456, [0, 3, 1, 4, 5, 6]), (0x4ac, [3, 5, 0, 1, 7, 4]), (0x56, [0, 3, 1, 4, 6, 7]), (0x4a3, [0, 1, 5, 7, 3, 6]), (0x4d, [0, 5, 7, 1, 6, 4]), (0x456, [0, 4, 2, 3, 5, 6]), (0x4ac, [4, 5, 0, 2, 7, 3]), (0x56, [0, 4, 2, 3, 6, 7]), (0x4d, [0, 5, 7, 2, 6, 3]), (0x4a3, [0, 2, 5, 7, 4, 6]), (0x4a1, [0, 5, 3, 4, 7, 6]), (0xd, [3, 4, 2, 1, 5, 6]), (0x4a1, [3, 4, 5, 7, 2, 1]), (0xd, [3, 4, 2, 1, 6, 7]), (0xc, [1, 5, 7, 3, 2, 6]), (0xc, [2, 5, 7, 4, 1, 6]), (0x4c, [3, 5, 7, 1, 4, 6]), (0x4c, [4, 5, 7, 2, 3, 6])]
theorem tagsOK120 : checkFootprintTags B120 6 tags120 = true := by decide +kernel
theorem labelsOK120 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags120 = true := by decide +kernel

theorem exact120_0 : taggedTail0 B120 tags120 = (0) := by
  decide +kernel

theorem exact120_1 : taggedTail1 B120 tags120 = (-11217518069024621669788800) := by
  decide +kernel

theorem exact120_2 : taggedTail2 B120 tags120 = (-11016699815529060714163200) := by
  decide +kernel

theorem exact120_3 : taggedTail3 B120 tags120 = (12974004799315851449433600) := by
  decide +kernel

theorem exact120_4 : taggedTail4 B120 tags120 = (15635120204272381719552000) := by
  decide +kernel

theorem taggedValue120 : taggedTail B120 tags120 = (6374907119034550785033600) := by
  unfold taggedTail
  rw [exact120_0, exact120_1, exact120_2, exact120_3, exact120_4]
  decide +kernel

end Erdos23Certificate87To88Core
