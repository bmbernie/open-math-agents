import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B215 : Matrix 8 := fromRows 8 #[0x76, 0x9, 0x9, 0x86, 0x1, 0x1, 0x1, 0x8]
def tags215 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x45e, [0, 3, 1, 2, 4, 6]), (0x49e, [0, 3, 1, 2, 7, 4]), (0x45e, [0, 3, 1, 2, 5, 6]), (0x49e, [0, 3, 1, 2, 7, 5]), (0x49e, [0, 3, 1, 2, 7, 6]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0x4b, [0, 1, 2, 4, 6, 7]), (0x4b, [0, 1, 2, 5, 6, 7]), (0x44d, [0, 1, 3, 4, 5, 6]), (0x456, [0, 3, 1, 7, 4, 5]), (0x456, [0, 3, 1, 7, 4, 6]), (0x456, [0, 3, 1, 7, 5, 6]), (0x4b, [0, 1, 4, 5, 6, 7]), (0x44d, [0, 2, 3, 4, 5, 6]), (0x456, [0, 3, 2, 7, 4, 5]), (0x456, [0, 3, 2, 7, 4, 6]), (0x456, [0, 3, 2, 7, 5, 6]), (0x4b, [0, 2, 4, 5, 6, 7]), (0x44c, [0, 3, 7, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 6]), (0xb, [3, 1, 2, 7, 4, 5]), (0xb, [3, 1, 2, 7, 4, 6]), (0xb, [3, 1, 2, 7, 5, 6]), (0x0, [1, 2, 4, 5, 6, 7]), (0x3, [3, 1, 7, 4, 5, 6]), (0x3, [3, 2, 7, 4, 5, 6])]
theorem tagsOK215 : checkFootprintTags B215 6 tags215 = true := by decide +kernel
theorem labelsOK215 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags215 = true := by decide +kernel

theorem exact215_0 : taggedTail0 B215 tags215 = (40571646012267980541206400) := by
  decide +kernel

theorem exact215_1 : taggedTail1 B215 tags215 = (107958708753429077404272000) := by
  decide +kernel

theorem exact215_2 : taggedTail2 B215 tags215 = (-28122267577201598816294400) := by
  decide +kernel

theorem exact215_3 : taggedTail3 B215 tags215 = (10035948306834210724243200) := by
  decide +kernel

theorem exact215_4 : taggedTail4 B215 tags215 = (0) := by
  decide +kernel

theorem taggedValue215 : taggedTail B215 tags215 = (130444035495329669853427200) := by
  unfold taggedTail
  rw [exact215_0, exact215_1, exact215_2, exact215_3, exact215_4]
  decide +kernel

end Erdos23Certificate87To88Core
