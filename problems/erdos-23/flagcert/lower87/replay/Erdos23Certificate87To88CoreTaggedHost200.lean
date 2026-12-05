import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B200 : Matrix 8 := fromRows 8 #[0x6, 0x9, 0x9, 0x6, 0x20, 0x10, 0x80, 0x40]
def tags200 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0x1e, [0, 3, 1, 2, 4, 6]), (0x1e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0x1e, [0, 3, 1, 2, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x4c, [0, 4, 5, 1, 2, 6]), (0x4c, [0, 4, 5, 1, 2, 7]), (0x4c, [0, 6, 7, 1, 2, 4]), (0x4c, [0, 6, 7, 1, 2, 5]), (0x4c, [1, 4, 5, 0, 3, 6]), (0x4c, [1, 4, 5, 0, 3, 7]), (0x4c, [1, 6, 7, 0, 3, 4]), (0x4c, [1, 6, 7, 0, 3, 5]), (0x4a0, [0, 4, 6, 7, 5, 1]), (0x4c, [2, 4, 5, 0, 3, 6]), (0x4c, [2, 4, 5, 0, 3, 7]), (0x4c, [2, 6, 7, 0, 3, 4]), (0x4c, [2, 6, 7, 0, 3, 5]), (0x4a0, [0, 4, 6, 7, 5, 2]), (0xc, [4, 6, 7, 5, 0, 3]), (0x4c, [3, 4, 5, 1, 2, 6]), (0x4c, [3, 4, 5, 1, 2, 7]), (0x4c, [3, 6, 7, 1, 2, 4]), (0x4c, [3, 6, 7, 1, 2, 5]), (0xc, [4, 6, 7, 5, 1, 2]), (0x4a0, [1, 4, 6, 7, 5, 3]), (0x4a0, [2, 4, 6, 7, 5, 3])]
theorem tagsOK200 : checkFootprintTags B200 6 tags200 = true := by decide +kernel
theorem labelsOK200 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags200 = true := by decide +kernel

theorem exact200_0 : taggedTail0 B200 tags200 = (0) := by
  decide +kernel

theorem exact200_1 : taggedTail1 B200 tags200 = (-216261865821824217690739200) := by
  decide +kernel

theorem exact200_2 : taggedTail2 B200 tags200 = (0) := by
  decide +kernel

theorem exact200_3 : taggedTail3 B200 tags200 = (90567180194841580007040000) := by
  decide +kernel

theorem exact200_4 : taggedTail4 B200 tags200 = (118585735906752000000000000) := by
  decide +kernel

theorem taggedValue200 : taggedTail B200 tags200 = (-7108949720230637683699200) := by
  unfold taggedTail
  rw [exact200_0, exact200_1, exact200_2, exact200_3, exact200_4]
  decide +kernel

end Erdos23Certificate87To88Core
