import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B119 : Matrix 8 := fromRows 8 #[0x66, 0x9, 0x11, 0x92, 0xc, 0x1, 0x1, 0x8]
def tags119 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [0, 3, 4, 2, 1, 6]), (0x4ec, [3, 0, 2, 4, 1, 7]), (0x44d, [0, 1, 3, 2, 5, 6]), (0x456, [0, 3, 1, 7, 2, 5]), (0x456, [0, 3, 1, 7, 2, 6]), (0x44d, [0, 2, 4, 1, 5, 6]), (0x4d, [0, 2, 4, 1, 5, 7]), (0x4d, [0, 2, 4, 1, 6, 7]), (0x4b, [0, 1, 2, 5, 6, 7]), (0x456, [0, 3, 1, 4, 5, 6]), (0x456, [3, 0, 1, 5, 4, 7]), (0x456, [3, 0, 1, 6, 4, 7]), (0x456, [0, 3, 1, 7, 5, 6]), (0xb, [0, 1, 5, 6, 4, 7]), (0x456, [0, 4, 2, 3, 5, 6]), (0x4ac, [0, 3, 4, 2, 7, 5]), (0x4ac, [0, 3, 4, 2, 7, 6]), (0x44c, [0, 3, 7, 2, 5, 6]), (0x4d, [0, 2, 4, 5, 6, 7]), (0x454, [0, 3, 4, 7, 5, 6]), (0xd, [3, 4, 2, 1, 5, 6]), (0x4d, [3, 4, 2, 1, 7, 5]), (0x4d, [3, 4, 2, 1, 7, 6]), (0x3, [3, 1, 7, 2, 5, 6]), (0x1, [2, 4, 1, 5, 6, 7]), (0xb, [3, 1, 4, 7, 5, 6]), (0xd, [3, 4, 2, 7, 5, 6])]
theorem tagsOK119 : checkFootprintTags B119 6 tags119 = true := by decide +kernel
theorem labelsOK119 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags119 = true := by decide +kernel

theorem exact119_0 : taggedTail0 B119 tags119 = (-75620292257815222540761600) := by
  decide +kernel

theorem exact119_1 : taggedTail1 B119 tags119 = (6674469207169319700192000) := by
  decide +kernel

theorem exact119_2 : taggedTail2 B119 tags119 = (61457042822035032367372800) := by
  decide +kernel

theorem exact119_3 : taggedTail3 B119 tags119 = (-10402714980868259446963200) := by
  decide +kernel

theorem exact119_4 : taggedTail4 B119 tags119 = (5905822092765338442240000) := by
  decide +kernel

theorem taggedValue119 : taggedTail B119 tags119 = (-11985673116713791477920000) := by
  unfold taggedTail
  rw [exact119_0, exact119_1, exact119_2, exact119_3, exact119_4]
  decide +kernel

end Erdos23Certificate87To88Core
