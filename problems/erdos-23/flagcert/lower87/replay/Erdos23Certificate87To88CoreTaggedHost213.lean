import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B213 : Matrix 8 := fromRows 8 #[0xf6, 0x9, 0x9, 0x6, 0x1, 0x1, 0x1, 0x1]
def tags213 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x45e, [0, 3, 1, 2, 4, 6]), (0x45e, [0, 3, 1, 2, 4, 7]), (0x45e, [0, 3, 1, 2, 5, 6]), (0x45e, [0, 3, 1, 2, 5, 7]), (0x45e, [0, 3, 1, 2, 6, 7]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x44b, [0, 1, 2, 4, 5, 7]), (0x44b, [0, 1, 2, 4, 6, 7]), (0x44b, [0, 1, 2, 5, 6, 7]), (0x44d, [0, 1, 3, 4, 5, 6]), (0x44d, [0, 1, 3, 4, 5, 7]), (0x44d, [0, 1, 3, 4, 6, 7]), (0x44d, [0, 1, 3, 5, 6, 7]), (0x44b, [0, 1, 4, 5, 6, 7]), (0x44d, [0, 2, 3, 4, 5, 6]), (0x44d, [0, 2, 3, 4, 5, 7]), (0x44d, [0, 2, 3, 4, 6, 7]), (0x44d, [0, 2, 3, 5, 6, 7]), (0x44b, [0, 2, 4, 5, 6, 7]), (0x4b, [0, 4, 5, 6, 7, 3]), (0x3, [3, 1, 2, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x1, [1, 3, 4, 5, 6, 7]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK213 : checkFootprintTags B213 6 tags213 = true := by decide +kernel
theorem labelsOK213 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags213 = true := by decide +kernel

theorem exact213_0 : taggedTail0 B213 tags213 = (-15395828369131289337811200) := by
  decide +kernel

theorem exact213_1 : taggedTail1 B213 tags213 = (63880069342413432356179200) := by
  decide +kernel

theorem exact213_2 : taggedTail2 B213 tags213 = (49850456479215206638694400) := by
  decide +kernel

theorem exact213_3 : taggedTail3 B213 tags213 = (61295158112689105603315200) := by
  decide +kernel

theorem exact213_4 : taggedTail4 B213 tags213 = (0) := by
  decide +kernel

theorem taggedValue213 : taggedTail B213 tags213 = (159629855565186455260377600) := by
  unfold taggedTail
  rw [exact213_0, exact213_1, exact213_2, exact213_3, exact213_4]
  decide +kernel

end Erdos23Certificate87To88Core
