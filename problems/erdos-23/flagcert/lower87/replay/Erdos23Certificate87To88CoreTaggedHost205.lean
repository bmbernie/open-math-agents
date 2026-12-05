import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B205 : Matrix 8 := fromRows 8 #[0x46, 0x9, 0x9, 0x6, 0xa0, 0x10, 0x1, 0x10]
def tags205 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 6, 4]), (0xce0, [0, 3, 4, 7, 1, 2]), (0x5e, [0, 3, 1, 2, 6, 5]), (0x1e, [0, 3, 1, 2, 5, 7]), (0x5e, [0, 3, 1, 2, 6, 7]), (0x44c, [0, 4, 5, 1, 2, 6]), (0x454, [0, 4, 5, 7, 1, 2]), (0x44c, [0, 4, 7, 1, 2, 6]), (0xb, [0, 1, 2, 6, 5, 7]), (0x4a1, [0, 1, 4, 5, 3, 6]), (0x454, [1, 4, 5, 7, 0, 3]), (0x4a1, [0, 1, 4, 7, 3, 6]), (0xd, [0, 1, 3, 6, 5, 7]), (0x454, [0, 4, 5, 7, 1, 6]), (0x4a1, [0, 2, 4, 5, 3, 6]), (0x454, [2, 4, 5, 7, 0, 3]), (0x4a1, [0, 2, 4, 7, 3, 6]), (0xd, [0, 2, 3, 6, 5, 7]), (0x454, [0, 4, 5, 7, 2, 6]), (0x4c, [4, 0, 6, 5, 7, 3]), (0x4c, [3, 4, 5, 1, 2, 6]), (0x454, [3, 4, 5, 7, 1, 2]), (0x4c, [3, 4, 7, 1, 2, 6]), (0x3, [3, 1, 2, 5, 6, 7]), (0x3, [4, 5, 7, 1, 2, 6]), (0x4c, [4, 1, 3, 5, 7, 6]), (0x4c, [4, 2, 3, 5, 7, 6])]
theorem tagsOK205 : checkFootprintTags B205 6 tags205 = true := by decide +kernel
theorem labelsOK205 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags205 = true := by decide +kernel

theorem exact205_0 : taggedTail0 B205 tags205 = (-48069106414338923735952000) := by
  decide +kernel

theorem exact205_1 : taggedTail1 B205 tags205 = (9015996939766477458192000) := by
  decide +kernel

theorem exact205_2 : taggedTail2 B205 tags205 = (35017513508734904387731200) := by
  decide +kernel

theorem exact205_3 : taggedTail3 B205 tags205 = (-4918783304748621975321600) := by
  decide +kernel

theorem exact205_4 : taggedTail4 B205 tags205 = (-3736060003716061937356800) := by
  decide +kernel

theorem taggedValue205 : taggedTail B205 tags205 = (-12690439274302225802707200) := by
  unfold taggedTail
  rw [exact205_0, exact205_1, exact205_2, exact205_3, exact205_4]
  decide +kernel

end Erdos23Certificate87To88Core
