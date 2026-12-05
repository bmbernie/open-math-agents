import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B162 : Matrix 8 := fromRows 8 #[0x6, 0xe9, 0xf1, 0x12, 0xc, 0x6, 0x6, 0x6]
def tags162 : List (RootTag 8) := [(0xcec, [1, 2, 4, 3, 0, 5]), (0xcec, [1, 2, 4, 3, 0, 6]), (0xcec, [1, 2, 4, 3, 0, 7]), (0x4de, [1, 2, 0, 5, 6, 3]), (0x4de, [1, 2, 0, 5, 7, 3]), (0x4de, [1, 2, 0, 6, 7, 3]), (0x4de, [2, 1, 0, 5, 6, 4]), (0x4de, [2, 1, 0, 5, 7, 4]), (0x4de, [2, 1, 0, 6, 7, 4]), (0xcde, [1, 2, 0, 5, 6, 7]), (0x44d, [1, 3, 4, 0, 5, 6]), (0x44d, [1, 3, 4, 0, 5, 7]), (0x44d, [1, 3, 4, 0, 6, 7]), (0x44b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 5, 6, 7, 4]), (0x44d, [2, 4, 3, 0, 5, 6]), (0x44d, [2, 4, 3, 0, 5, 7]), (0x44d, [2, 4, 3, 0, 6, 7]), (0x4b, [2, 0, 5, 6, 7, 3]), (0x44b, [2, 0, 4, 5, 6, 7]), (0x1, [3, 4, 0, 5, 6, 7]), (0xcec, [1, 2, 4, 3, 5, 6]), (0xcec, [1, 2, 4, 3, 5, 7]), (0xcec, [1, 2, 4, 3, 6, 7]), (0x4de, [1, 2, 5, 6, 7, 3]), (0x4de, [2, 1, 5, 6, 7, 4]), (0x44d, [1, 3, 4, 5, 6, 7]), (0x44d, [2, 4, 3, 5, 6, 7])]
theorem tagsOK162 : checkFootprintTags B162 6 tags162 = true := by decide +kernel
theorem labelsOK162 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags162 = true := by decide +kernel

theorem exact162_0 : taggedTail0 B162 tags162 = (-31640406032927326454150400) := by
  decide +kernel

theorem exact162_1 : taggedTail1 B162 tags162 = (-29327181896397737494368000) := by
  decide +kernel

theorem exact162_2 : taggedTail2 B162 tags162 = (69663692127558401249241600) := by
  decide +kernel

theorem exact162_3 : taggedTail3 B162 tags162 = (-118132251847121678329958400) := by
  decide +kernel

theorem exact162_4 : taggedTail4 B162 tags162 = (176438451960084885898982400) := by
  decide +kernel

theorem taggedValue162 : taggedTail B162 tags162 = (67002304311196544869747200) := by
  unfold taggedTail
  rw [exact162_0, exact162_1, exact162_2, exact162_3, exact162_4]
  decide +kernel

end Erdos23Certificate87To88Core
