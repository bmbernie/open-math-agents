import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B324 : Matrix 8 := fromRows 8 #[0x6, 0x39, 0x19, 0x6, 0x6, 0x42, 0xa0, 0x40]
def tags324 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0xde, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0xce2, [1, 2, 5, 6, 0, 3]), (0x5e, [1, 2, 0, 3, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0xce2, [1, 2, 5, 6, 0, 4]), (0x5e, [1, 2, 0, 4, 5, 7]), (0xce0, [0, 4, 6, 7, 1, 2]), (0x4ac, [0, 6, 5, 1, 7, 2]), (0x44d, [1, 5, 6, 0, 3, 4]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x44c, [1, 6, 7, 0, 3, 4]), (0x456, [1, 6, 5, 7, 0, 3]), (0x456, [1, 6, 5, 7, 0, 4]), (0x44c, [2, 5, 6, 0, 3, 4]), (0xb, [2, 0, 3, 4, 5, 7]), (0x44c, [2, 6, 7, 0, 3, 4]), (0x454, [2, 6, 5, 7, 0, 3]), (0x454, [2, 6, 5, 7, 0, 4]), (0x3, [6, 5, 7, 0, 3, 4]), (0xce2, [1, 2, 5, 6, 3, 4]), (0x5e, [1, 2, 3, 4, 5, 7]), (0xce0, [1, 2, 6, 7, 3, 4]), (0x4ac, [3, 6, 5, 1, 7, 2]), (0x4ac, [4, 6, 5, 1, 7, 2]), (0x456, [1, 6, 5, 7, 3, 4]), (0x454, [2, 6, 5, 7, 3, 4])]
theorem tagsOK324 : checkFootprintTags B324 6 tags324 = true := by decide +kernel
theorem labelsOK324 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags324 = true := by decide +kernel

theorem exact324_0 : taggedTail0 B324 tags324 = (-25498036661952093191481600) := by
  decide +kernel

theorem exact324_1 : taggedTail1 B324 tags324 = (-22116677034770127938304000) := by
  decide +kernel

theorem exact324_2 : taggedTail2 B324 tags324 = (85696615323689127429960000) := by
  decide +kernel

theorem exact324_3 : taggedTail3 B324 tags324 = (19020387212346096557280000) := by
  decide +kernel

theorem exact324_4 : taggedTail4 B324 tags324 = (65030006879061753461040000) := by
  decide +kernel

theorem taggedValue324 : taggedTail B324 tags324 = (122132295718374756318494400) := by
  unfold taggedTail
  rw [exact324_0, exact324_1, exact324_2, exact324_3, exact324_4]
  decide +kernel

end Erdos23Certificate87To88Core
