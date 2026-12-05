import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B295 : Matrix 8 := fromRows 8 #[0x6, 0x99, 0x19, 0x6, 0x6, 0x40, 0x20, 0x2]
def tags295 : List (RootTag 8) := [(0xde, [1, 2, 0, 3, 4, 5]), (0xde, [1, 2, 0, 3, 4, 6]), (0x4de, [1, 2, 0, 3, 4, 7]), (0xce0, [0, 3, 5, 6, 1, 2]), (0x5e, [1, 2, 0, 3, 7, 5]), (0x5e, [1, 2, 0, 3, 7, 6]), (0xce0, [0, 4, 5, 6, 1, 2]), (0x5e, [1, 2, 0, 4, 7, 5]), (0x5e, [1, 2, 0, 4, 7, 6]), (0x4a1, [0, 1, 5, 6, 7, 2]), (0x44c, [1, 5, 6, 0, 3, 4]), (0x4b, [1, 0, 3, 4, 7, 5]), (0x4b, [1, 0, 3, 4, 7, 6]), (0x44c, [1, 5, 6, 0, 3, 7]), (0x44c, [1, 5, 6, 0, 4, 7]), (0x44c, [2, 5, 6, 0, 3, 4]), (0xb, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0x4c, [2, 5, 6, 0, 3, 7]), (0x4c, [2, 5, 6, 0, 4, 7]), (0x1, [5, 6, 0, 3, 4, 7]), (0xce0, [1, 2, 5, 6, 3, 4]), (0x5e, [1, 2, 3, 4, 7, 5]), (0x5e, [1, 2, 3, 4, 7, 6]), (0x4a1, [1, 3, 5, 6, 2, 7]), (0x4a1, [1, 4, 5, 6, 2, 7]), (0x44c, [1, 5, 6, 3, 4, 7]), (0x4c, [2, 5, 6, 3, 4, 7])]
theorem tagsOK295 : checkFootprintTags B295 6 tags295 = true := by decide +kernel
theorem labelsOK295 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags295 = true := by decide +kernel

theorem exact295_0 : taggedTail0 B295 tags295 = (-65522006415040628645049600) := by
  decide +kernel

theorem exact295_1 : taggedTail1 B295 tags295 = (-74187722858692321340409600) := by
  decide +kernel

theorem exact295_2 : taggedTail2 B295 tags295 = (-40958383585676555987798400) := by
  decide +kernel

theorem exact295_3 : taggedTail3 B295 tags295 = (46959487336138755918182400) := by
  decide +kernel

theorem exact295_4 : taggedTail4 B295 tags295 = (111886239433261724813232000) := by
  decide +kernel

theorem taggedValue295 : taggedTail B295 tags295 = (-21822386090009025241843200) := by
  unfold taggedTail
  rw [exact295_0, exact295_1, exact295_2, exact295_3, exact295_4]
  decide +kernel

end Erdos23Certificate87To88Core
