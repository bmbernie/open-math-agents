import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B225 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x46, 0x81, 0x1, 0x8, 0x10]
def tags225 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x49e, [0, 3, 1, 2, 6, 4]), (0xce2, [0, 3, 4, 7, 1, 2]), (0x49e, [0, 3, 1, 2, 6, 5]), (0x5e, [0, 3, 1, 2, 5, 7]), (0x5e, [3, 0, 1, 2, 6, 7]), (0x4b, [0, 1, 2, 4, 5, 6]), (0x44d, [0, 4, 7, 1, 2, 5]), (0x4d, [0, 4, 7, 1, 2, 6]), (0xb, [0, 1, 2, 5, 6, 7]), (0x456, [0, 3, 1, 6, 4, 5]), (0x4a3, [0, 1, 4, 7, 3, 5]), (0x4ac, [3, 4, 0, 1, 7, 6]), (0x56, [0, 3, 1, 6, 5, 7]), (0x4d, [0, 4, 7, 1, 5, 6]), (0x456, [0, 3, 2, 6, 4, 5]), (0x4a3, [0, 2, 4, 7, 3, 5]), (0x4ac, [3, 4, 0, 2, 7, 6]), (0x56, [0, 3, 2, 6, 5, 7]), (0x4d, [0, 4, 7, 2, 5, 6]), (0x4a1, [0, 4, 3, 6, 7, 5]), (0xb, [3, 1, 2, 6, 4, 5]), (0x4c, [3, 4, 7, 1, 2, 5]), (0x44c, [3, 4, 7, 1, 2, 6]), (0xb, [3, 1, 2, 6, 5, 7]), (0x1, [4, 7, 1, 2, 5, 6]), (0x4c, [3, 4, 7, 1, 6, 5]), (0x4c, [3, 4, 7, 2, 6, 5])]
theorem tagsOK225 : checkFootprintTags B225 6 tags225 = true := by decide +kernel
theorem labelsOK225 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags225 = true := by decide +kernel

theorem exact225_0 : taggedTail0 B225 tags225 = (-31350666422923456897622400) := by
  decide +kernel

theorem exact225_1 : taggedTail1 B225 tags225 = (-3940703454272495619744000) := by
  decide +kernel

theorem exact225_2 : taggedTail2 B225 tags225 = (19661408234152819947177600) := by
  decide +kernel

theorem exact225_3 : taggedTail3 B225 tags225 = (62377091854920888998947200) := by
  decide +kernel

theorem exact225_4 : taggedTail4 B225 tags225 = (9773616832672362197587200) := by
  decide +kernel

theorem taggedValue225 : taggedTail B225 tags225 = (56520747044550118626345600) := by
  unfold taggedTail
  rw [exact225_0, exact225_1, exact225_2, exact225_3, exact225_4]
  decide +kernel

end Erdos23Certificate87To88Core
