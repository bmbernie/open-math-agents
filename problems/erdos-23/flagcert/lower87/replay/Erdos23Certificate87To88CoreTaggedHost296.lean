import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B296 : Matrix 8 := fromRows 8 #[0x6, 0x19, 0x19, 0x6, 0x6, 0xc0, 0x20, 0x20]
def tags296 : List (RootTag 8) := [(0xde, [1, 2, 0, 3, 4, 5]), (0xde, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0xce0, [0, 3, 5, 6, 1, 2]), (0xce0, [0, 3, 5, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 6, 7]), (0xce0, [0, 4, 5, 6, 1, 2]), (0xce0, [0, 4, 5, 7, 1, 2]), (0x1e, [0, 4, 1, 2, 6, 7]), (0x454, [0, 5, 6, 7, 1, 2]), (0x44c, [1, 5, 6, 0, 3, 4]), (0x44c, [1, 5, 7, 0, 3, 4]), (0xb, [1, 0, 3, 4, 6, 7]), (0x454, [1, 5, 6, 7, 0, 3]), (0x454, [1, 5, 6, 7, 0, 4]), (0x44c, [2, 5, 6, 0, 3, 4]), (0x44c, [2, 5, 7, 0, 3, 4]), (0xb, [2, 0, 3, 4, 6, 7]), (0x454, [2, 5, 6, 7, 0, 3]), (0x454, [2, 5, 6, 7, 0, 4]), (0x3, [5, 6, 7, 0, 3, 4]), (0xce0, [1, 2, 5, 6, 3, 4]), (0xce0, [1, 2, 5, 7, 3, 4]), (0x1e, [1, 2, 3, 4, 6, 7]), (0x454, [3, 5, 6, 7, 1, 2]), (0x454, [4, 5, 6, 7, 1, 2]), (0x454, [1, 5, 6, 7, 3, 4]), (0x454, [2, 5, 6, 7, 3, 4])]
theorem tagsOK296 : checkFootprintTags B296 6 tags296 = true := by decide +kernel
theorem labelsOK296 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags296 = true := by decide +kernel

theorem exact296_0 : taggedTail0 B296 tags296 = (-24085664893323833087174400) := by
  decide +kernel

theorem exact296_1 : taggedTail1 B296 tags296 = (9851075881996783201200000) := by
  decide +kernel

theorem exact296_2 : taggedTail2 B296 tags296 = (96335629147943930669068800) := by
  decide +kernel

theorem exact296_3 : taggedTail3 B296 tags296 = (0) := by
  decide +kernel

theorem exact296_4 : taggedTail4 B296 tags296 = (-3809769062795245986105600) := by
  decide +kernel

theorem taggedValue296 : taggedTail B296 tags296 = (78291271073821634796988800) := by
  unfold taggedTail
  rw [exact296_0, exact296_1, exact296_2, exact296_3, exact296_4]
  decide +kernel

end Erdos23Certificate87To88Core
