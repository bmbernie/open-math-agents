import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B198 : Matrix 8 := fromRows 8 #[0x6, 0x9, 0x9, 0x6, 0x0, 0x0, 0x0, 0x0]
def tags198 : List (RootTag 8) := [(0x1e, [0, 3, 1, 2, 4, 5]), (0x1e, [0, 3, 1, 2, 4, 6]), (0x1e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0x1e, [0, 3, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x3, [0, 1, 2, 4, 5, 6]), (0x3, [0, 1, 2, 4, 5, 7]), (0x3, [0, 1, 2, 4, 6, 7]), (0x3, [0, 1, 2, 5, 6, 7]), (0x3, [1, 0, 3, 4, 5, 6]), (0x3, [1, 0, 3, 4, 5, 7]), (0x3, [1, 0, 3, 4, 6, 7]), (0x3, [1, 0, 3, 5, 6, 7]), (0x1, [0, 1, 4, 5, 6, 7]), (0x3, [2, 0, 3, 4, 5, 6]), (0x3, [2, 0, 3, 4, 5, 7]), (0x3, [2, 0, 3, 4, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x1, [0, 2, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x3, [3, 1, 2, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x1, [1, 3, 4, 5, 6, 7]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK198 : checkFootprintTags B198 6 tags198 = true := by decide +kernel
theorem labelsOK198 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags198 = true := by decide +kernel

theorem exact198_0 : taggedTail0 B198 tags198 = (-308145885194666578893926400) := by
  decide +kernel

theorem exact198_1 : taggedTail1 B198 tags198 = (394374687970288429374220800) := by
  decide +kernel

theorem exact198_2 : taggedTail2 B198 tags198 = (0) := by
  decide +kernel

theorem exact198_3 : taggedTail3 B198 tags198 = (0) := by
  decide +kernel

theorem exact198_4 : taggedTail4 B198 tags198 = (0) := by
  decide +kernel

theorem taggedValue198 : taggedTail B198 tags198 = (86228802775621850480294400) := by
  unfold taggedTail
  rw [exact198_0, exact198_1, exact198_2, exact198_3, exact198_4]
  decide +kernel

end Erdos23Certificate87To88Core
