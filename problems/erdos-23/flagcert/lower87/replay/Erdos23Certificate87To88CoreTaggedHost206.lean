import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B206 : Matrix 8 := fromRows 8 #[0x46, 0x9, 0x9, 0x6, 0x20, 0x10, 0x81, 0x40]
def tags206 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 6, 4]), (0x1e, [0, 3, 1, 2, 4, 7]), (0x5e, [0, 3, 1, 2, 6, 5]), (0x1e, [0, 3, 1, 2, 5, 7]), (0xce2, [0, 3, 6, 7, 1, 2]), (0x44c, [0, 4, 5, 1, 2, 6]), (0x4c, [0, 4, 5, 1, 2, 7]), (0x4d, [0, 6, 7, 1, 2, 4]), (0x4d, [0, 6, 7, 1, 2, 5]), (0x4a1, [0, 1, 4, 5, 3, 6]), (0x4c, [1, 4, 5, 0, 3, 7]), (0x56, [1, 6, 0, 7, 3, 4]), (0x56, [1, 6, 0, 7, 3, 5]), (0x4a1, [0, 6, 4, 5, 7, 1]), (0x4a1, [0, 2, 4, 5, 3, 6]), (0x4c, [2, 4, 5, 0, 3, 7]), (0x56, [2, 6, 0, 7, 3, 4]), (0x56, [2, 6, 0, 7, 3, 5]), (0x4a1, [0, 6, 4, 5, 7, 2]), (0x4c, [6, 4, 5, 0, 7, 3]), (0x4c, [3, 4, 5, 1, 2, 6]), (0x4c, [3, 4, 5, 1, 2, 7]), (0x4c, [3, 6, 7, 1, 2, 4]), (0x4c, [3, 6, 7, 1, 2, 5]), (0xc, [4, 6, 7, 5, 1, 2]), (0x4a0, [1, 4, 6, 7, 5, 3]), (0x4a0, [2, 4, 6, 7, 5, 3])]
theorem tagsOK206 : checkFootprintTags B206 6 tags206 = true := by decide +kernel
theorem labelsOK206 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags206 = true := by decide +kernel

theorem exact206_0 : taggedTail0 B206 tags206 = (0) := by
  decide +kernel

theorem exact206_1 : taggedTail1 B206 tags206 = (-71276059344725308848211200) := by
  decide +kernel

theorem exact206_2 : taggedTail2 B206 tags206 = (768743383265127658560000) := by
  decide +kernel

theorem exact206_3 : taggedTail3 B206 tags206 = (-59544661820483316221539200) := by
  decide +kernel

theorem exact206_4 : taggedTail4 B206 tags206 = (146779443002122876573689600) := by
  decide +kernel

theorem taggedValue206 : taggedTail B206 tags206 = (16727465220179379162499200) := by
  unfold taggedTail
  rw [exact206_0, exact206_1, exact206_2, exact206_3, exact206_4]
  decide +kernel

end Erdos23Certificate87To88Core
