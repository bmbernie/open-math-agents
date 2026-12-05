import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B255 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0x61, 0x90, 0x10, 0x20]
def tags255 : List (RootTag 8) := [(0xce2, [0, 3, 4, 5, 1, 2]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0xce0, [0, 3, 5, 7, 1, 2]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x455, [0, 4, 5, 6, 1, 2]), (0x456, [0, 5, 4, 7, 1, 2]), (0x4d, [0, 4, 6, 1, 2, 7]), (0x4c, [0, 5, 7, 1, 2, 6]), (0x456, [4, 1, 0, 3, 5, 6]), (0x4ac, [1, 5, 4, 0, 7, 3]), (0x56, [1, 4, 0, 6, 3, 7]), (0x4c, [1, 5, 7, 0, 3, 6]), (0x4a3, [4, 0, 5, 7, 1, 6]), (0x456, [4, 2, 0, 3, 5, 6]), (0x4ac, [2, 5, 4, 0, 7, 3]), (0x56, [2, 4, 0, 6, 3, 7]), (0x4c, [2, 5, 7, 0, 3, 6]), (0x4a3, [4, 0, 5, 7, 2, 6]), (0x4d, [4, 5, 7, 0, 6, 3]), (0x454, [3, 4, 5, 6, 1, 2]), (0x454, [3, 5, 4, 7, 1, 2]), (0x4c, [3, 4, 6, 1, 2, 7]), (0x4c, [3, 5, 7, 1, 2, 6]), (0xd, [4, 5, 7, 6, 1, 2]), (0x4a1, [4, 5, 1, 3, 7, 6]), (0x4a1, [4, 5, 2, 3, 7, 6])]
theorem tagsOK255 : checkFootprintTags B255 6 tags255 = true := by decide +kernel
theorem labelsOK255 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags255 = true := by decide +kernel

theorem exact255_0 : taggedTail0 B255 tags255 = (0) := by
  decide +kernel

theorem exact255_1 : taggedTail1 B255 tags255 = (-56699874438418128106828800) := by
  decide +kernel

theorem exact255_2 : taggedTail2 B255 tags255 = (-63467962392220229528366400) := by
  decide +kernel

theorem exact255_3 : taggedTail3 B255 tags255 = (101140549954361561328480000) := by
  decide +kernel

theorem exact255_4 : taggedTail4 B255 tags255 = (24993550031493788419305600) := by
  decide +kernel

theorem taggedValue255 : taggedTail B255 tags255 = (5966263155216992112590400) := by
  unfold taggedTail
  rw [exact255_0, exact255_1, exact255_2, exact255_3, exact255_4]
  decide +kernel

end Erdos23Certificate87To88Core
