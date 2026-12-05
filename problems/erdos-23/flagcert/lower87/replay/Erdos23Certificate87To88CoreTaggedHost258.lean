import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B258 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0x21, 0x50, 0xa0, 0x40]
def tags258 : List (RootTag 8) := [(0xce2, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0xce0, [0, 3, 5, 6, 1, 2]), (0x1e, [0, 3, 1, 2, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x456, [0, 5, 4, 6, 1, 2]), (0x4d, [0, 4, 5, 1, 2, 7]), (0x44c, [0, 6, 7, 1, 2, 4]), (0x454, [0, 6, 5, 7, 1, 2]), (0x4ac, [1, 5, 4, 0, 6, 3]), (0x56, [1, 4, 0, 5, 3, 7]), (0x4a1, [0, 1, 6, 7, 3, 4]), (0x454, [1, 6, 5, 7, 0, 3]), (0x4ac, [0, 6, 5, 4, 7, 1]), (0x4ac, [2, 5, 4, 0, 6, 3]), (0x56, [2, 4, 0, 5, 3, 7]), (0x4a1, [0, 2, 6, 7, 3, 4]), (0x454, [2, 6, 5, 7, 0, 3]), (0x4ac, [0, 6, 5, 4, 7, 2]), (0x56, [4, 6, 5, 7, 0, 3]), (0x454, [3, 5, 4, 6, 1, 2]), (0x4c, [3, 4, 5, 1, 2, 7]), (0x4c, [3, 6, 7, 1, 2, 4]), (0x454, [3, 6, 5, 7, 1, 2]), (0xd, [5, 6, 7, 4, 1, 2]), (0x4a1, [5, 6, 1, 3, 7, 4]), (0x4a1, [5, 6, 2, 3, 7, 4])]
theorem tagsOK258 : checkFootprintTags B258 6 tags258 = true := by decide +kernel
theorem labelsOK258 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags258 = true := by decide +kernel

theorem exact258_0 : taggedTail0 B258 tags258 = (0) := by
  decide +kernel

theorem exact258_1 : taggedTail1 B258 tags258 = (-28460842292612687799168000) := by
  decide +kernel

theorem exact258_2 : taggedTail2 B258 tags258 = (-29201504901414649567780800) := by
  decide +kernel

theorem exact258_3 : taggedTail3 B258 tags258 = (73404129162248546796806400) := by
  decide +kernel

theorem exact258_4 : taggedTail4 B258 tags258 = (-18606026049080407833110400) := by
  decide +kernel

theorem taggedValue258 : taggedTail B258 tags258 = (-2864244080859198403252800) := by
  unfold taggedTail
  rw [exact258_0, exact258_1, exact258_2, exact258_3, exact258_4]
  decide +kernel

end Erdos23Certificate87To88Core
