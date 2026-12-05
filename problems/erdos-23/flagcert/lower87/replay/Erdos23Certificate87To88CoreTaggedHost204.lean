import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B204 : Matrix 8 := fromRows 8 #[0x46, 0x9, 0x9, 0x86, 0x20, 0x10, 0x1, 0x8]
def tags204 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 6, 4]), (0x5e, [3, 0, 1, 2, 7, 4]), (0x5e, [0, 3, 1, 2, 6, 5]), (0x5e, [3, 0, 1, 2, 7, 5]), (0x49e, [0, 3, 1, 2, 7, 6]), (0x44c, [0, 4, 5, 1, 2, 6]), (0x4c, [0, 4, 5, 1, 2, 7]), (0xb, [0, 1, 2, 6, 4, 7]), (0xb, [0, 1, 2, 6, 5, 7]), (0x4a1, [0, 1, 4, 5, 3, 6]), (0x4a1, [1, 3, 4, 5, 7, 0]), (0x56, [0, 3, 1, 7, 6, 4]), (0x56, [0, 3, 1, 7, 6, 5]), (0x4c, [0, 4, 5, 1, 6, 7]), (0x4a1, [0, 2, 4, 5, 3, 6]), (0x4a1, [2, 3, 4, 5, 7, 0]), (0x56, [0, 3, 2, 7, 6, 4]), (0x56, [0, 3, 2, 7, 6, 5]), (0x4c, [0, 4, 5, 2, 6, 7]), (0x4a0, [0, 3, 4, 5, 7, 6]), (0x4c, [3, 4, 5, 1, 2, 6]), (0x44c, [3, 4, 5, 1, 2, 7]), (0xb, [3, 1, 2, 7, 4, 6]), (0xb, [3, 1, 2, 7, 5, 6]), (0x1, [4, 5, 1, 2, 6, 7]), (0x4c, [3, 4, 5, 1, 7, 6]), (0x4c, [3, 4, 5, 2, 7, 6])]
theorem tagsOK204 : checkFootprintTags B204 6 tags204 = true := by decide +kernel
theorem labelsOK204 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags204 = true := by decide +kernel

theorem exact204_0 : taggedTail0 B204 tags204 = (-34346583464161935415968000) := by
  decide +kernel

theorem exact204_1 : taggedTail1 B204 tags204 = (-107644694045012029308096000) := by
  decide +kernel

theorem exact204_2 : taggedTail2 B204 tags204 = (151520671742691949921939200) := by
  decide +kernel

theorem exact204_3 : taggedTail3 B204 tags204 = (122351636718627363563433600) := by
  decide +kernel

theorem exact204_4 : taggedTail4 B204 tags204 = (-68365816870737367666828800) := by
  decide +kernel

theorem taggedValue204 : taggedTail B204 tags204 = (63515214081407981094480000) := by
  unfold taggedTail
  rw [exact204_0, exact204_1, exact204_2, exact204_3, exact204_4]
  decide +kernel

end Erdos23Certificate87To88Core
