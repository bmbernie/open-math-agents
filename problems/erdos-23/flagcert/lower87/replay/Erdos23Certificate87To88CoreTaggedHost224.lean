import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B224 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0xc6, 0x1, 0x1, 0x8, 0x8]
def tags224 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x49e, [0, 3, 1, 2, 6, 4]), (0x49e, [0, 3, 1, 2, 7, 4]), (0x49e, [0, 3, 1, 2, 6, 5]), (0x49e, [0, 3, 1, 2, 7, 5]), (0x45e, [3, 0, 1, 2, 6, 7]), (0x4b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0xb, [0, 1, 2, 4, 6, 7]), (0xb, [0, 1, 2, 5, 6, 7]), (0x456, [0, 3, 1, 6, 4, 5]), (0x456, [0, 3, 1, 7, 4, 5]), (0x456, [3, 0, 1, 4, 6, 7]), (0x456, [3, 0, 1, 5, 6, 7]), (0xb, [0, 1, 4, 5, 6, 7]), (0x456, [0, 3, 2, 6, 4, 5]), (0x456, [0, 3, 2, 7, 4, 5]), (0x456, [3, 0, 2, 4, 6, 7]), (0x456, [3, 0, 2, 5, 6, 7]), (0xb, [0, 2, 4, 5, 6, 7]), (0x454, [0, 3, 6, 7, 4, 5]), (0xb, [3, 1, 2, 6, 4, 5]), (0xb, [3, 1, 2, 7, 4, 5]), (0x4b, [3, 1, 2, 6, 7, 4]), (0x4b, [3, 1, 2, 6, 7, 5]), (0x0, [1, 2, 4, 5, 6, 7]), (0xb, [3, 1, 6, 7, 4, 5]), (0xb, [3, 2, 6, 7, 4, 5])]
theorem tagsOK224 : checkFootprintTags B224 6 tags224 = true := by decide +kernel
theorem labelsOK224 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags224 = true := by decide +kernel

theorem exact224_0 : taggedTail0 B224 tags224 = (-82358381559272721377011200) := by
  decide +kernel

theorem exact224_1 : taggedTail1 B224 tags224 = (49251815250360443489779200) := by
  decide +kernel

theorem exact224_2 : taggedTail2 B224 tags224 = (134483803892725188143232000) := by
  decide +kernel

theorem exact224_3 : taggedTail3 B224 tags224 = (40020027586405620702220800) := by
  decide +kernel

theorem exact224_4 : taggedTail4 B224 tags224 = (0) := by
  decide +kernel

theorem taggedValue224 : taggedTail B224 tags224 = (141397265170218530958220800) := by
  unfold taggedTail
  rw [exact224_0, exact224_1, exact224_2, exact224_3, exact224_4]
  decide +kernel

end Erdos23Certificate87To88Core
