import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B114 : Matrix 8 := fromRows 8 #[0x6, 0x9, 0x11, 0x12, 0xc, 0xc0, 0x20, 0x20]
def tags114 : List (RootTag 8) := [(0xec, [0, 3, 4, 2, 1, 5]), (0xec, [0, 3, 4, 2, 1, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x4a1, [0, 1, 5, 6, 3, 2]), (0x4a1, [0, 1, 5, 7, 3, 2]), (0xd, [0, 1, 3, 2, 6, 7]), (0x4a1, [0, 2, 5, 6, 4, 1]), (0x4a1, [0, 2, 5, 7, 4, 1]), (0xd, [0, 2, 4, 1, 6, 7]), (0x454, [0, 5, 6, 7, 1, 2]), (0x4a1, [1, 3, 5, 6, 4, 0]), (0x4a1, [1, 3, 5, 7, 4, 0]), (0xd, [1, 3, 4, 0, 6, 7]), (0x454, [1, 5, 6, 7, 0, 3]), (0x4c, [5, 0, 1, 6, 7, 4]), (0x4a1, [2, 4, 5, 6, 3, 0]), (0x4a1, [2, 4, 5, 7, 3, 0]), (0xd, [2, 4, 3, 0, 6, 7]), (0x4c, [5, 0, 2, 6, 7, 3]), (0x454, [2, 5, 6, 7, 0, 4]), (0x4c, [5, 3, 4, 6, 7, 0]), (0x4a1, [3, 4, 5, 6, 2, 1]), (0x4a1, [3, 4, 5, 7, 2, 1]), (0xd, [3, 4, 2, 1, 6, 7]), (0x4c, [5, 1, 3, 6, 7, 2]), (0x4c, [5, 2, 4, 6, 7, 1]), (0x454, [3, 5, 6, 7, 1, 4]), (0x454, [4, 5, 6, 7, 2, 3])]
theorem tagsOK114 : checkFootprintTags B114 6 tags114 = true := by decide +kernel
theorem labelsOK114 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags114 = true := by decide +kernel

theorem exact114_0 : taggedTail0 B114 tags114 = (0) := by
  decide +kernel

theorem exact114_1 : taggedTail1 B114 tags114 = (-112260944741313780935712000) := by
  decide +kernel

theorem exact114_2 : taggedTail2 B114 tags114 = (299786177842759334151936000) := by
  decide +kernel

theorem exact114_3 : taggedTail3 B114 tags114 = (-138406005956766452991264000) := by
  decide +kernel

theorem exact114_4 : taggedTail4 B114 tags114 = (0) := by
  decide +kernel

theorem taggedValue114 : taggedTail B114 tags114 = (49119227144679100224960000) := by
  unfold taggedTail
  rw [exact114_0, exact114_1, exact114_2, exact114_3, exact114_4]
  decide +kernel

end Erdos23Certificate87To88Core
