import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B223 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x46, 0x1, 0x1, 0x8, 0x0]
def tags223 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x49e, [0, 3, 1, 2, 6, 4]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x49e, [0, 3, 1, 2, 6, 5]), (0x5e, [0, 3, 1, 2, 5, 7]), (0x5e, [3, 0, 1, 2, 6, 7]), (0x4b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0xb, [0, 1, 2, 4, 6, 7]), (0xb, [0, 1, 2, 5, 6, 7]), (0x456, [0, 3, 1, 6, 4, 5]), (0x4d, [0, 1, 3, 4, 5, 7]), (0x56, [0, 3, 1, 6, 4, 7]), (0x56, [0, 3, 1, 6, 5, 7]), (0xb, [0, 1, 4, 5, 6, 7]), (0x456, [0, 3, 2, 6, 4, 5]), (0x4d, [0, 2, 3, 4, 5, 7]), (0x56, [0, 3, 2, 6, 4, 7]), (0x56, [0, 3, 2, 6, 5, 7]), (0xb, [0, 2, 4, 5, 6, 7]), (0x4c, [0, 3, 6, 4, 5, 7]), (0xb, [3, 1, 2, 6, 4, 5]), (0x3, [3, 1, 2, 4, 5, 7]), (0xb, [3, 1, 2, 6, 4, 7]), (0xb, [3, 1, 2, 6, 5, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x3, [3, 1, 6, 4, 5, 7]), (0x3, [3, 2, 6, 4, 5, 7])]
theorem tagsOK223 : checkFootprintTags B223 6 tags223 = true := by decide +kernel
theorem labelsOK223 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags223 = true := by decide +kernel

theorem exact223_0 : taggedTail0 B223 tags223 = (54905468040200880560198400) := by
  decide +kernel

theorem exact223_1 : taggedTail1 B223 tags223 = (41766638130702168965712000) := by
  decide +kernel

theorem exact223_2 : taggedTail2 B223 tags223 = (-14665560643977130199116800) := by
  decide +kernel

theorem exact223_3 : taggedTail3 B223 tags223 = (16088104377111037076668800) := by
  decide +kernel

theorem exact223_4 : taggedTail4 B223 tags223 = (0) := by
  decide +kernel

theorem taggedValue223 : taggedTail B223 tags223 = (98094649904036956403462400) := by
  unfold taggedTail
  rw [exact223_0, exact223_1, exact223_2, exact223_3, exact223_4]
  decide +kernel

end Erdos23Certificate87To88Core
