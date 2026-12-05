import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B318 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x99, 0x6, 0x6, 0x2, 0x2, 0x4]
def tags318 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0x4de, [2, 1, 0, 3, 4, 7]), (0x45e, [1, 2, 0, 3, 5, 6]), (0x49e, [1, 2, 0, 3, 7, 5]), (0x49e, [1, 2, 0, 3, 7, 6]), (0x45e, [1, 2, 0, 4, 5, 6]), (0x49e, [1, 2, 0, 4, 7, 5]), (0x49e, [1, 2, 0, 4, 7, 6]), (0x456, [1, 2, 0, 7, 5, 6]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 4, 5, 6, 7]), (0xb, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 7, 5]), (0x4b, [2, 0, 3, 4, 7, 6]), (0xb, [2, 0, 3, 7, 5, 6]), (0xb, [2, 0, 4, 7, 5, 6]), (0x0, [0, 3, 4, 5, 6, 7]), (0x45e, [1, 2, 3, 4, 5, 6]), (0x49e, [1, 2, 3, 4, 7, 5]), (0x49e, [1, 2, 3, 4, 7, 6]), (0x456, [1, 2, 3, 7, 5, 6]), (0x456, [1, 2, 4, 7, 5, 6]), (0x4b, [1, 3, 4, 5, 6, 7]), (0xb, [2, 3, 4, 7, 5, 6])]
theorem tagsOK318 : checkFootprintTags B318 6 tags318 = true := by decide +kernel
theorem labelsOK318 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags318 = true := by decide +kernel

theorem exact318_0 : taggedTail0 B318 tags318 = (-68190961685969896754313600) := by
  decide +kernel

theorem exact318_1 : taggedTail1 B318 tags318 = (236923351631070428609884800) := by
  decide +kernel

theorem exact318_2 : taggedTail2 B318 tags318 = (-76042007600342082528441600) := by
  decide +kernel

theorem exact318_3 : taggedTail3 B318 tags318 = (68125608627151584114576000) := by
  decide +kernel

theorem exact318_4 : taggedTail4 B318 tags318 = (0) := by
  decide +kernel

theorem taggedValue318 : taggedTail B318 tags318 = (160815990971910033441705600) := by
  unfold taggedTail
  rw [exact318_0, exact318_1, exact318_2, exact318_3, exact318_4]
  decide +kernel

end Erdos23Certificate87To88Core
