import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B230 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x6, 0x41, 0x1, 0x90, 0x40]
def tags230 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [0, 3, 1, 2, 5, 6]), (0x5e, [0, 3, 1, 2, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x44d, [0, 4, 6, 1, 2, 5]), (0x4b, [0, 1, 2, 4, 5, 7]), (0x456, [0, 6, 4, 7, 1, 2]), (0x44c, [0, 6, 7, 1, 2, 5]), (0x4a3, [0, 1, 4, 6, 3, 5]), (0x4d, [0, 1, 3, 4, 5, 7]), (0x4ac, [1, 6, 4, 0, 7, 3]), (0x4a1, [0, 1, 6, 7, 3, 5]), (0x456, [0, 6, 4, 7, 1, 5]), (0x4a3, [0, 2, 4, 6, 3, 5]), (0x4d, [0, 2, 3, 4, 5, 7]), (0x4ac, [2, 6, 4, 0, 7, 3]), (0x4a1, [0, 2, 6, 7, 3, 5]), (0x456, [0, 6, 4, 7, 2, 5]), (0x56, [0, 6, 4, 7, 5, 3]), (0x4c, [3, 4, 6, 1, 2, 5]), (0x3, [3, 1, 2, 4, 5, 7]), (0x454, [3, 6, 4, 7, 1, 2]), (0x4c, [3, 6, 7, 1, 2, 5]), (0x3, [6, 4, 7, 1, 2, 5]), (0x4c, [6, 1, 3, 4, 7, 5]), (0x4c, [6, 2, 3, 4, 7, 5])]
theorem tagsOK230 : checkFootprintTags B230 6 tags230 = true := by decide +kernel
theorem labelsOK230 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags230 = true := by decide +kernel

theorem exact230_0 : taggedTail0 B230 tags230 = (-39560304232532201908752000) := by
  decide +kernel

theorem exact230_1 : taggedTail1 B230 tags230 = (18859762722894322156214400) := by
  decide +kernel

theorem exact230_2 : taggedTail2 B230 tags230 = (-52533112776862538787355200) := by
  decide +kernel

theorem exact230_3 : taggedTail3 B230 tags230 = (32869637989744033946764800) := by
  decide +kernel

theorem exact230_4 : taggedTail4 B230 tags230 = (75979487269969914551558400) := by
  decide +kernel

theorem taggedValue230 : taggedTail B230 tags230 = (35615470973213529958430400) := by
  unfold taggedTail
  rw [exact230_0, exact230_1, exact230_2, exact230_3, exact230_4]
  decide +kernel

end Erdos23Certificate87To88Core
