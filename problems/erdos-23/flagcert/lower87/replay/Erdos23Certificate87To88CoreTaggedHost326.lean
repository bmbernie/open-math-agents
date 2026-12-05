import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B326 : Matrix 8 := fromRows 8 #[0x6, 0x39, 0x39, 0x6, 0x6, 0x6, 0x80, 0x40]
def tags326 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0xde, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0xde, [1, 2, 0, 3, 5, 6]), (0xde, [1, 2, 0, 3, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0xde, [1, 2, 0, 4, 5, 6]), (0xde, [1, 2, 0, 4, 5, 7]), (0xce0, [0, 4, 6, 7, 1, 2]), (0xce0, [0, 5, 6, 7, 1, 2]), (0x4b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x44c, [1, 6, 7, 0, 3, 4]), (0x44c, [1, 6, 7, 0, 3, 5]), (0x44c, [1, 6, 7, 0, 4, 5]), (0x4b, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 5, 7]), (0x44c, [2, 6, 7, 0, 3, 4]), (0x44c, [2, 6, 7, 0, 3, 5]), (0x44c, [2, 6, 7, 0, 4, 5]), (0x1, [6, 7, 0, 3, 4, 5]), (0xde, [1, 2, 3, 4, 5, 6]), (0xde, [1, 2, 3, 4, 5, 7]), (0xce0, [1, 2, 6, 7, 3, 4]), (0xce0, [1, 2, 6, 7, 3, 5]), (0xce0, [1, 2, 6, 7, 4, 5]), (0x44c, [1, 6, 7, 3, 4, 5]), (0x44c, [2, 6, 7, 3, 4, 5])]
theorem tagsOK326 : checkFootprintTags B326 6 tags326 = true := by decide +kernel
theorem labelsOK326 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags326 = true := by decide +kernel

theorem exact326_0 : taggedTail0 B326 tags326 = (-42716426686043224221792000) := by
  decide +kernel

theorem exact326_1 : taggedTail1 B326 tags326 = (-3856324765524225166540800) := by
  decide +kernel

theorem exact326_2 : taggedTail2 B326 tags326 = (-914217444593037182671488000) := by
  decide +kernel

theorem exact326_3 : taggedTail3 B326 tags326 = (0) := by
  decide +kernel

theorem exact326_4 : taggedTail4 B326 tags326 = (1010860598987630314554355200) := by
  decide +kernel

theorem taggedValue326 : taggedTail B326 tags326 = (50070402943025682494534400) := by
  unfold taggedTail
  rw [exact326_0, exact326_1, exact326_2, exact326_3, exact326_4]
  decide +kernel

end Erdos23Certificate87To88Core
