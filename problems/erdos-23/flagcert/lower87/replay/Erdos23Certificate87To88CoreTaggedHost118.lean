import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B118 : Matrix 8 := fromRows 8 #[0x66, 0x89, 0x11, 0x12, 0xc, 0x1, 0x1, 0x2]
def tags118 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [0, 3, 4, 2, 1, 6]), (0x4ec, [1, 2, 4, 3, 0, 7]), (0x44d, [0, 1, 3, 2, 5, 6]), (0x455, [0, 1, 3, 7, 2, 5]), (0x455, [0, 1, 3, 7, 2, 6]), (0x44d, [0, 2, 4, 1, 5, 6]), (0x4a3, [0, 1, 2, 4, 7, 5]), (0x4a3, [0, 1, 2, 4, 7, 6]), (0x44d, [0, 1, 7, 2, 5, 6]), (0x456, [0, 3, 1, 4, 5, 6]), (0x4a3, [1, 0, 3, 4, 5, 7]), (0x4a3, [1, 0, 3, 4, 6, 7]), (0x455, [0, 1, 3, 7, 5, 6]), (0x4d, [0, 1, 7, 5, 6, 4]), (0x456, [0, 4, 2, 3, 5, 6]), (0x56, [0, 4, 2, 3, 5, 7]), (0x56, [0, 4, 2, 3, 6, 7]), (0xb, [0, 2, 5, 6, 3, 7]), (0x4d, [0, 2, 4, 5, 6, 7]), (0x4c, [0, 3, 4, 5, 6, 7]), (0xd, [3, 4, 2, 1, 5, 6]), (0x56, [1, 4, 3, 2, 7, 5]), (0x56, [1, 4, 3, 2, 7, 6]), (0x3, [1, 3, 7, 2, 5, 6]), (0xc, [1, 2, 4, 7, 5, 6]), (0xd, [1, 3, 4, 7, 5, 6]), (0x3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK118 : checkFootprintTags B118 6 tags118 = true := by decide +kernel
theorem labelsOK118 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags118 = true := by decide +kernel

theorem exact118_0 : taggedTail0 B118 tags118 = (50143030741884465504844800) := by
  decide +kernel

theorem exact118_1 : taggedTail1 B118 tags118 = (-68716992371392757225692800) := by
  decide +kernel

theorem exact118_2 : taggedTail2 B118 tags118 = (23621510212329572408342400) := by
  decide +kernel

theorem exact118_3 : taggedTail3 B118 tags118 = (23609424629152655795289600) := by
  decide +kernel

theorem exact118_4 : taggedTail4 B118 tags118 = (6351698170819613366784000) := by
  decide +kernel

theorem taggedValue118 : taggedTail B118 tags118 = (35008671382793549849568000) := by
  unfold taggedTail
  rw [exact118_0, exact118_1, exact118_2, exact118_3, exact118_4]
  decide +kernel

end Erdos23Certificate87To88Core
