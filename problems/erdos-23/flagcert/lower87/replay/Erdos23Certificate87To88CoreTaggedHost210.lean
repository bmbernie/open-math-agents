import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B210 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x6, 0x1, 0x0, 0x0, 0x0]
def tags210 : List (RootTag 8) := [(0x5e, [0, 3, 1, 2, 4, 5]), (0x5e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x1e, [0, 3, 1, 2, 5, 6]), (0x1e, [0, 3, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0xb, [0, 1, 2, 4, 5, 6]), (0xb, [0, 1, 2, 4, 5, 7]), (0xb, [0, 1, 2, 4, 6, 7]), (0x3, [0, 1, 2, 5, 6, 7]), (0xd, [0, 1, 3, 4, 5, 6]), (0xd, [0, 1, 3, 4, 5, 7]), (0xd, [0, 1, 3, 4, 6, 7]), (0x3, [1, 0, 3, 5, 6, 7]), (0x3, [0, 1, 4, 5, 6, 7]), (0xd, [0, 2, 3, 4, 5, 6]), (0xd, [0, 2, 3, 4, 5, 7]), (0xd, [0, 2, 3, 4, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x3, [0, 2, 4, 5, 6, 7]), (0x1, [0, 4, 3, 5, 6, 7]), (0x3, [3, 1, 2, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x1, [1, 3, 4, 5, 6, 7]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK210 : checkFootprintTags B210 6 tags210 = true := by decide +kernel
theorem labelsOK210 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags210 = true := by decide +kernel

theorem exact210_0 : taggedTail0 B210 tags210 = (21277550464938657784742400) := by
  decide +kernel

theorem exact210_1 : taggedTail1 B210 tags210 = (-6490750338432653633942400) := by
  decide +kernel

theorem exact210_2 : taggedTail2 B210 tags210 = (0) := by
  decide +kernel

theorem exact210_3 : taggedTail3 B210 tags210 = (0) := by
  decide +kernel

theorem exact210_4 : taggedTail4 B210 tags210 = (0) := by
  decide +kernel

theorem taggedValue210 : taggedTail B210 tags210 = (14786800126506004150800000) := by
  unfold taggedTail
  rw [exact210_0, exact210_1, exact210_2, exact210_3, exact210_4]
  decide +kernel

end Erdos23Certificate87To88Core
