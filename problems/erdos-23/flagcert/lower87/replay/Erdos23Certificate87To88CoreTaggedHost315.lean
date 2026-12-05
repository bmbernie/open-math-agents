import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B315 : Matrix 8 := fromRows 8 #[0x6, 0x39, 0x19, 0x6, 0x6, 0x2, 0x0, 0x0]
def tags315 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0xde, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x5e, [1, 2, 0, 3, 5, 6]), (0x5e, [1, 2, 0, 3, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x5e, [1, 2, 0, 4, 5, 6]), (0x5e, [1, 2, 0, 4, 5, 7]), (0x1e, [0, 4, 1, 2, 6, 7]), (0xd, [0, 1, 5, 2, 6, 7]), (0x4b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0xb, [1, 0, 3, 4, 6, 7]), (0xb, [1, 0, 3, 5, 6, 7]), (0xb, [1, 0, 4, 5, 6, 7]), (0xb, [2, 0, 3, 4, 5, 6]), (0xb, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x3, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x5e, [1, 2, 3, 4, 5, 6]), (0x5e, [1, 2, 3, 4, 5, 7]), (0x1e, [1, 2, 3, 4, 6, 7]), (0xd, [1, 3, 2, 5, 6, 7]), (0xd, [1, 4, 2, 5, 6, 7]), (0xb, [1, 3, 4, 5, 6, 7]), (0x3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK315 : checkFootprintTags B315 6 tags315 = true := by decide +kernel
theorem labelsOK315 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags315 = true := by decide +kernel

theorem exact315_0 : taggedTail0 B315 tags315 = (93002891730937788017433600) := by
  decide +kernel

theorem exact315_1 : taggedTail1 B315 tags315 = (-30656904188059167579763200) := by
  decide +kernel

theorem exact315_2 : taggedTail2 B315 tags315 = (-42686539264465097976460800) := by
  decide +kernel

theorem exact315_3 : taggedTail3 B315 tags315 = (11700420627698607019852800) := by
  decide +kernel

theorem exact315_4 : taggedTail4 B315 tags315 = (0) := by
  decide +kernel

theorem taggedValue315 : taggedTail B315 tags315 = (31359868906112129481062400) := by
  unfold taggedTail
  rw [exact315_0, exact315_1, exact315_2, exact315_3, exact315_4]
  decide +kernel

end Erdos23Certificate87To88Core
