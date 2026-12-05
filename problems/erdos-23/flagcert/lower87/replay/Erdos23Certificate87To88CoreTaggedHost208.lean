import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B208 : Matrix 8 := fromRows 8 #[0x6, 0x9, 0x9, 0x6, 0xe0, 0x10, 0x10, 0x10]
def tags208 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0xce0, [0, 3, 4, 6, 1, 2]), (0xce0, [0, 3, 4, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 5, 6]), (0x1e, [0, 3, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x454, [0, 4, 5, 6, 1, 2]), (0x454, [0, 4, 5, 7, 1, 2]), (0x454, [0, 4, 6, 7, 1, 2]), (0x3, [0, 1, 2, 5, 6, 7]), (0x454, [1, 4, 5, 6, 0, 3]), (0x454, [1, 4, 5, 7, 0, 3]), (0x454, [1, 4, 6, 7, 0, 3]), (0x3, [1, 0, 3, 5, 6, 7]), (0x44c, [4, 0, 1, 5, 6, 7]), (0x454, [2, 4, 5, 6, 0, 3]), (0x454, [2, 4, 5, 7, 0, 3]), (0x454, [2, 4, 6, 7, 0, 3]), (0x3, [2, 0, 3, 5, 6, 7]), (0x44c, [4, 0, 2, 5, 6, 7]), (0xb, [4, 5, 6, 7, 0, 3]), (0x454, [3, 4, 5, 6, 1, 2]), (0x454, [3, 4, 5, 7, 1, 2]), (0x454, [3, 4, 6, 7, 1, 2]), (0x3, [3, 1, 2, 5, 6, 7]), (0xb, [4, 5, 6, 7, 1, 2]), (0x44c, [4, 1, 3, 5, 6, 7]), (0x44c, [4, 2, 3, 5, 6, 7])]
theorem tagsOK208 : checkFootprintTags B208 6 tags208 = true := by decide +kernel
theorem labelsOK208 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags208 = true := by decide +kernel

theorem exact208_0 : taggedTail0 B208 tags208 = (-119098152826164933186124800) := by
  decide +kernel

theorem exact208_1 : taggedTail1 B208 tags208 = (-58710967525402428327206400) := by
  decide +kernel

theorem exact208_2 : taggedTail2 B208 tags208 = (-241769491881705874735142400) := by
  decide +kernel

theorem exact208_3 : taggedTail3 B208 tags208 = (0) := by
  decide +kernel

theorem exact208_4 : taggedTail4 B208 tags208 = (343311030744355168986816000) := by
  decide +kernel

theorem taggedValue208 : taggedTail B208 tags208 = (-76267581488918067261657600) := by
  unfold taggedTail
  rw [exact208_0, exact208_1, exact208_2, exact208_3, exact208_4]
  decide +kernel

end Erdos23Certificate87To88Core
