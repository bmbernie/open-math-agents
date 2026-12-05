import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B117 : Matrix 8 := fromRows 8 #[0xe6, 0x9, 0x11, 0x12, 0xc, 0x1, 0x1, 0x1]
def tags117 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [0, 3, 4, 2, 1, 6]), (0x4ec, [0, 3, 4, 2, 1, 7]), (0x44d, [0, 1, 3, 2, 5, 6]), (0x44d, [0, 1, 3, 2, 5, 7]), (0x44d, [0, 1, 3, 2, 6, 7]), (0x44d, [0, 2, 4, 1, 5, 6]), (0x44d, [0, 2, 4, 1, 5, 7]), (0x44d, [0, 2, 4, 1, 6, 7]), (0x44b, [0, 1, 2, 5, 6, 7]), (0x456, [0, 3, 1, 4, 5, 6]), (0x456, [0, 3, 1, 4, 5, 7]), (0x456, [0, 3, 1, 4, 6, 7]), (0x44d, [0, 1, 3, 5, 6, 7]), (0x4b, [0, 1, 5, 6, 7, 4]), (0x456, [0, 4, 2, 3, 5, 6]), (0x456, [0, 4, 2, 3, 5, 7]), (0x456, [0, 4, 2, 3, 6, 7]), (0x4b, [0, 2, 5, 6, 7, 3]), (0x44d, [0, 2, 4, 5, 6, 7]), (0x44c, [0, 3, 4, 5, 6, 7]), (0xd, [3, 4, 2, 1, 5, 6]), (0xd, [3, 4, 2, 1, 5, 7]), (0xd, [3, 4, 2, 1, 6, 7]), (0x1, [1, 3, 2, 5, 6, 7]), (0x1, [2, 4, 1, 5, 6, 7]), (0x3, [3, 1, 4, 5, 6, 7]), (0x3, [4, 2, 3, 5, 6, 7])]
theorem tagsOK117 : checkFootprintTags B117 6 tags117 = true := by decide +kernel
theorem labelsOK117 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags117 = true := by decide +kernel

theorem exact117_0 : taggedTail0 B117 tags117 = (-155528842274853794324524800) := by
  decide +kernel

theorem exact117_1 : taggedTail1 B117 tags117 = (144465080433830502454396800) := by
  decide +kernel

theorem exact117_2 : taggedTail2 B117 tags117 = (-23853032928133377971731200) := by
  decide +kernel

theorem exact117_3 : taggedTail3 B117 tags117 = (0) := by
  decide +kernel

theorem exact117_4 : taggedTail4 B117 tags117 = (53917703912669568256512000) := by
  decide +kernel

theorem taggedValue117 : taggedTail B117 tags117 = (19000909143512898414652800) := by
  unfold taggedTail
  rw [exact117_0, exact117_1, exact117_2, exact117_3, exact117_4]
  decide +kernel

end Erdos23Certificate87To88Core
