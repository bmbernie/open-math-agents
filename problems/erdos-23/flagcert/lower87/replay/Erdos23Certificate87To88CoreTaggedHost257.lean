import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B257 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0x21, 0xd0, 0x20, 0x20]
def tags257 : List (RootTag 8) := [(0xce2, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0xce0, [0, 3, 5, 6, 1, 2]), (0xce0, [0, 3, 5, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x456, [0, 5, 4, 6, 1, 2]), (0x456, [0, 5, 4, 7, 1, 2]), (0xb, [0, 1, 2, 4, 6, 7]), (0x454, [0, 5, 6, 7, 1, 2]), (0x4ac, [1, 5, 4, 0, 6, 3]), (0x4ac, [1, 5, 4, 0, 7, 3]), (0xd, [0, 1, 3, 4, 6, 7]), (0x454, [1, 5, 6, 7, 0, 3]), (0x456, [5, 0, 4, 1, 6, 7]), (0x4ac, [2, 5, 4, 0, 6, 3]), (0x4ac, [2, 5, 4, 0, 7, 3]), (0xd, [0, 2, 3, 4, 6, 7]), (0x454, [2, 5, 6, 7, 0, 3]), (0x456, [5, 0, 4, 2, 6, 7]), (0x4d, [5, 4, 0, 6, 7, 3]), (0x454, [3, 5, 4, 6, 1, 2]), (0x454, [3, 5, 4, 7, 1, 2]), (0x3, [3, 1, 2, 4, 6, 7]), (0x454, [3, 5, 6, 7, 1, 2]), (0xb, [5, 4, 6, 7, 1, 2]), (0x44c, [5, 1, 3, 4, 6, 7]), (0x44c, [5, 2, 3, 4, 6, 7])]
theorem tagsOK257 : checkFootprintTags B257 6 tags257 = true := by decide +kernel
theorem labelsOK257 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags257 = true := by decide +kernel

theorem exact257_0 : taggedTail0 B257 tags257 = (-23950147399079000731977600) := by
  decide +kernel

theorem exact257_1 : taggedTail1 B257 tags257 = (-2939254543712799354787200) := by
  decide +kernel

theorem exact257_2 : taggedTail2 B257 tags257 = (-192318483169412719582627200) := by
  decide +kernel

theorem exact257_3 : taggedTail3 B257 tags257 = (180465985726211233036800) := by
  decide +kernel

theorem exact257_4 : taggedTail4 B257 tags257 = (222686957367027170006918400) := by
  decide +kernel

theorem taggedValue257 : taggedTail B257 tags257 = (3659538240548861570563200) := by
  unfold taggedTail
  rw [exact257_0, exact257_1, exact257_2, exact257_3, exact257_4]
  decide +kernel

end Erdos23Certificate87To88Core
