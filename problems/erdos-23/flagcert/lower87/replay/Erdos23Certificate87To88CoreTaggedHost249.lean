import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B249 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x26, 0xc1, 0x8, 0x10, 0x10]
def tags249 : List (RootTag 8) := [(0x49e, [0, 3, 1, 2, 5, 4]), (0xce2, [0, 3, 4, 6, 1, 2]), (0xce2, [0, 3, 4, 7, 1, 2]), (0x5e, [3, 0, 1, 2, 5, 6]), (0x5e, [3, 0, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x4d, [0, 4, 6, 1, 2, 5]), (0x4d, [0, 4, 7, 1, 2, 5]), (0x455, [0, 4, 6, 7, 1, 2]), (0x3, [0, 1, 2, 5, 6, 7]), (0x4ac, [3, 4, 0, 1, 6, 5]), (0x4ac, [3, 4, 0, 1, 7, 5]), (0x456, [4, 1, 0, 3, 6, 7]), (0xd, [1, 3, 5, 0, 6, 7]), (0x4d, [4, 0, 1, 6, 7, 5]), (0x4ac, [3, 4, 0, 2, 6, 5]), (0x4ac, [3, 4, 0, 2, 7, 5]), (0x456, [4, 2, 0, 3, 6, 7]), (0xd, [2, 3, 5, 0, 6, 7]), (0x4d, [4, 0, 2, 6, 7, 5]), (0x44c, [4, 3, 5, 0, 6, 7]), (0x44c, [3, 4, 6, 1, 2, 5]), (0x44c, [3, 4, 7, 1, 2, 5]), (0x454, [3, 4, 6, 7, 1, 2]), (0xb, [3, 1, 2, 5, 6, 7]), (0x3, [4, 6, 7, 1, 2, 5]), (0x454, [3, 4, 6, 7, 1, 5]), (0x454, [3, 4, 6, 7, 2, 5])]
theorem tagsOK249 : checkFootprintTags B249 6 tags249 = true := by decide +kernel
theorem labelsOK249 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags249 = true := by decide +kernel

theorem exact249_0 : taggedTail0 B249 tags249 = (-65258030658273707110051200) := by
  decide +kernel

theorem exact249_1 : taggedTail1 B249 tags249 = (38511923797621713340972800) := by
  decide +kernel

theorem exact249_2 : taggedTail2 B249 tags249 = (53543172369179427216489600) := by
  decide +kernel

theorem exact249_3 : taggedTail3 B249 tags249 = (-1560464830171404902592000) := by
  decide +kernel

theorem exact249_4 : taggedTail4 B249 tags249 = (-12063401903696207732582400) := by
  decide +kernel

theorem taggedValue249 : taggedTail B249 tags249 = (13173198774659820812236800) := by
  unfold taggedTail
  rw [exact249_0, exact249_1, exact249_2, exact249_3, exact249_4]
  decide +kernel

end Erdos23Certificate87To88Core
