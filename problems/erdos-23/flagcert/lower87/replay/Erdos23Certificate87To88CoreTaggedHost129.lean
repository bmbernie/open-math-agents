import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B129 : Matrix 8 := fromRows 8 #[0x26, 0x9, 0x11, 0x52, 0xc, 0x81, 0x8, 0x20]
def tags129 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [3, 0, 2, 4, 1, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x456, [0, 3, 1, 6, 2, 5]), (0x4a3, [0, 1, 5, 7, 3, 2]), (0x56, [0, 3, 1, 6, 2, 7]), (0x4d, [0, 2, 4, 1, 5, 6]), (0x4a3, [0, 2, 5, 7, 4, 1]), (0xd, [0, 2, 4, 1, 6, 7]), (0x4d, [0, 5, 7, 1, 2, 6]), (0x456, [3, 0, 1, 5, 4, 6]), (0x4ac, [3, 5, 0, 1, 7, 4]), (0x4d, [3, 1, 0, 4, 6, 7]), (0x4ac, [3, 5, 0, 1, 7, 6]), (0xd, [0, 5, 7, 1, 4, 6]), (0x4ac, [0, 3, 4, 2, 6, 5]), (0x4ac, [4, 5, 0, 2, 7, 3]), (0x56, [2, 3, 4, 6, 0, 7]), (0x4a1, [0, 5, 3, 6, 7, 2]), (0x56, [2, 5, 0, 7, 4, 6]), (0x454, [3, 5, 0, 7, 4, 6]), (0x4d, [3, 4, 2, 1, 6, 5]), (0x4a1, [3, 4, 5, 7, 2, 1]), (0x4d, [3, 4, 2, 1, 6, 7]), (0x4c, [3, 5, 7, 1, 6, 2]), (0xc, [2, 5, 7, 4, 1, 6]), (0x44c, [3, 5, 7, 1, 4, 6]), (0x4a1, [3, 4, 5, 7, 2, 6])]
theorem tagsOK129 : checkFootprintTags B129 6 tags129 = true := by decide +kernel
theorem labelsOK129 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags129 = true := by decide +kernel

theorem exact129_0 : taggedTail0 B129 tags129 = (0) := by
  decide +kernel

theorem exact129_1 : taggedTail1 B129 tags129 = (-30965237820999760338864000) := by
  decide +kernel

theorem exact129_2 : taggedTail2 B129 tags129 = (32212017269568169346568000) := by
  decide +kernel

theorem exact129_3 : taggedTail3 B129 tags129 = (-26624478293341769827238400) := by
  decide +kernel

theorem exact129_4 : taggedTail4 B129 tags129 = (20354910626250721797120000) := by
  decide +kernel

theorem taggedValue129 : taggedTail B129 tags129 = (-5022788218522639022414400) := by
  unfold taggedTail
  rw [exact129_0, exact129_1, exact129_2, exact129_3, exact129_4]
  decide +kernel

end Erdos23Certificate87To88Core
