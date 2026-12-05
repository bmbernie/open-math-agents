import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B235 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x86, 0x41, 0x41, 0x30, 0x8]
def tags235 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x49e, [0, 3, 1, 2, 7, 4]), (0xce2, [0, 3, 5, 6, 1, 2]), (0x49e, [0, 3, 1, 2, 7, 5]), (0x5e, [3, 0, 1, 2, 7, 6]), (0x45e, [0, 6, 4, 5, 1, 2]), (0x4b, [0, 1, 2, 4, 5, 7]), (0x4d, [0, 4, 6, 1, 2, 7]), (0x4d, [0, 5, 6, 1, 2, 7]), (0xce2, [0, 6, 1, 3, 4, 5]), (0x456, [0, 3, 1, 7, 4, 5]), (0x4ac, [3, 4, 0, 1, 6, 7]), (0x4ac, [3, 5, 0, 1, 6, 7]), (0x5e, [0, 6, 4, 5, 1, 7]), (0xce2, [0, 6, 2, 3, 4, 5]), (0x456, [0, 3, 2, 7, 4, 5]), (0x4ac, [3, 4, 0, 2, 6, 7]), (0x4ac, [3, 5, 0, 2, 6, 7]), (0x5e, [0, 6, 4, 5, 2, 7]), (0xce0, [0, 6, 3, 7, 4, 5]), (0x454, [3, 6, 4, 5, 1, 2]), (0xb, [3, 1, 2, 7, 4, 5]), (0x44c, [3, 4, 6, 1, 2, 7]), (0x44c, [3, 5, 6, 1, 2, 7]), (0x3, [6, 4, 5, 1, 2, 7]), (0x454, [3, 6, 4, 5, 1, 7]), (0x454, [3, 6, 4, 5, 2, 7])]
theorem tagsOK235 : checkFootprintTags B235 6 tags235 = true := by decide +kernel
theorem labelsOK235 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags235 = true := by decide +kernel

theorem exact235_0 : taggedTail0 B235 tags235 = (-13917103849793808615811200) := by
  decide +kernel

theorem exact235_1 : taggedTail1 B235 tags235 = (38545270602593574449865600) := by
  decide +kernel

theorem exact235_2 : taggedTail2 B235 tags235 = (-156135672170176035698755200) := by
  decide +kernel

theorem exact235_3 : taggedTail3 B235 tags235 = (40168372029958184810659200) := by
  decide +kernel

theorem exact235_4 : taggedTail4 B235 tags235 = (180834958505613566118643200) := by
  decide +kernel

theorem taggedValue235 : taggedTail B235 tags235 = (89495825118195481064601600) := by
  unfold taggedTail
  rw [exact235_0, exact235_1, exact235_2, exact235_3, exact235_4]
  decide +kernel

end Erdos23Certificate87To88Core
