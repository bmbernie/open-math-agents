import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B124 : Matrix 8 := fromRows 8 #[0x26, 0x49, 0x11, 0x12, 0x8c, 0x1, 0x2, 0x10]
def tags124 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [1, 2, 4, 3, 0, 6]), (0x4ec, [4, 0, 1, 3, 2, 7]), (0x455, [0, 1, 3, 6, 2, 5]), (0x4d, [0, 1, 3, 2, 5, 7]), (0x4d, [1, 0, 2, 3, 6, 7]), (0x4a3, [0, 1, 2, 4, 6, 5]), (0x456, [0, 4, 2, 7, 1, 5]), (0x4ac, [1, 4, 2, 0, 7, 6]), (0x4d, [0, 1, 6, 2, 5, 7]), (0x4a3, [1, 0, 3, 4, 5, 6]), (0x4ac, [0, 4, 3, 1, 7, 5]), (0x456, [1, 4, 3, 7, 0, 6]), (0x4d, [1, 0, 5, 3, 6, 7]), (0x4a1, [0, 1, 4, 7, 6, 5]), (0x56, [0, 4, 2, 3, 5, 6]), (0x456, [4, 0, 2, 5, 3, 7]), (0x4d, [4, 2, 0, 3, 7, 6]), (0x3, [0, 2, 5, 3, 6, 7]), (0x56, [0, 4, 2, 7, 5, 6]), (0x4c, [4, 0, 5, 3, 7, 6]), (0x56, [1, 4, 3, 2, 6, 5]), (0x4d, [4, 3, 1, 2, 7, 5]), (0x456, [4, 1, 3, 6, 2, 7]), (0x3, [1, 3, 6, 2, 5, 7]), (0x4c, [4, 1, 6, 2, 7, 5]), (0x56, [1, 4, 3, 7, 6, 5]), (0xb, [4, 2, 3, 7, 5, 6])]
theorem tagsOK124 : checkFootprintTags B124 6 tags124 = true := by decide +kernel
theorem labelsOK124 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags124 = true := by decide +kernel

theorem exact124_0 : taggedTail0 B124 tags124 = (-43368013587001608516537600) := by
  decide +kernel

theorem exact124_1 : taggedTail1 B124 tags124 = (-11141127067391023360550400) := by
  decide +kernel

theorem exact124_2 : taggedTail2 B124 tags124 = (56723340800354291266867200) := by
  decide +kernel

theorem exact124_3 : taggedTail3 B124 tags124 = (-1350525921157861655731200) := by
  decide +kernel

theorem exact124_4 : taggedTail4 B124 tags124 = (5009513308554018686976000) := by
  decide +kernel

theorem taggedValue124 : taggedTail B124 tags124 = (5873187533357816421024000) := by
  unfold taggedTail
  rw [exact124_0, exact124_1, exact124_2, exact124_3, exact124_4]
  decide +kernel

end Erdos23Certificate87To88Core
