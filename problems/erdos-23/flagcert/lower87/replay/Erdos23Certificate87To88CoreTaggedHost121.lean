import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B121 : Matrix 8 := fromRows 8 #[0x66, 0x9, 0x11, 0x12, 0xc, 0x81, 0x81, 0x60]
def tags121 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [0, 3, 4, 2, 1, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x44d, [0, 1, 3, 2, 5, 6]), (0x4a3, [0, 1, 5, 7, 3, 2]), (0x4a3, [0, 1, 6, 7, 3, 2]), (0x44d, [0, 2, 4, 1, 5, 6]), (0x4a3, [0, 2, 5, 7, 4, 1]), (0x4a3, [0, 2, 6, 7, 4, 1]), (0x45e, [0, 7, 5, 6, 1, 2]), (0x456, [0, 3, 1, 4, 5, 6]), (0x4ac, [3, 5, 0, 1, 7, 4]), (0x4ac, [3, 6, 0, 1, 7, 4]), (0xce2, [0, 7, 1, 3, 5, 6]), (0x5e, [0, 7, 5, 6, 1, 4]), (0x456, [0, 4, 2, 3, 5, 6]), (0x4ac, [4, 5, 0, 2, 7, 3]), (0x4ac, [4, 6, 0, 2, 7, 3]), (0x5e, [0, 7, 5, 6, 2, 3]), (0xce2, [0, 7, 2, 4, 5, 6]), (0xce0, [0, 7, 3, 4, 5, 6]), (0xd, [3, 4, 2, 1, 5, 6]), (0x4a1, [3, 4, 5, 7, 2, 1]), (0x4a1, [3, 4, 6, 7, 2, 1]), (0x4c, [7, 1, 3, 5, 6, 2]), (0x4c, [7, 2, 4, 5, 6, 1]), (0x454, [3, 7, 5, 6, 1, 4]), (0x454, [4, 7, 5, 6, 2, 3])]
theorem tagsOK121 : checkFootprintTags B121 6 tags121 = true := by decide +kernel
theorem labelsOK121 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags121 = true := by decide +kernel

theorem exact121_0 : taggedTail0 B121 tags121 = (0) := by
  decide +kernel

theorem exact121_1 : taggedTail1 B121 tags121 = (-27040506391162963965571200) := by
  decide +kernel

theorem exact121_2 : taggedTail2 B121 tags121 = (-51915961972180314034800000) := by
  decide +kernel

theorem exact121_3 : taggedTail3 B121 tags121 = (116283621329459845921555200) := by
  decide +kernel

theorem exact121_4 : taggedTail4 B121 tags121 = (7565430925158547825843200) := by
  decide +kernel

theorem taggedValue121 : taggedTail B121 tags121 = (44892583891275115747027200) := by
  unfold taggedTail
  rw [exact121_0, exact121_1, exact121_2, exact121_3, exact121_4]
  decide +kernel

end Erdos23Certificate87To88Core
