import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B214 : Matrix 8 := fromRows 8 #[0x76, 0x89, 0x9, 0x6, 0x1, 0x1, 0x1, 0x2]
def tags214 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x45e, [0, 3, 1, 2, 4, 6]), (0x4ad, [0, 1, 3, 2, 7, 4]), (0x45e, [0, 3, 1, 2, 5, 6]), (0x4ad, [0, 1, 3, 2, 7, 5]), (0x4ad, [0, 1, 3, 2, 7, 6]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x44d, [0, 1, 7, 2, 4, 5]), (0x44d, [0, 1, 7, 2, 4, 6]), (0x44d, [0, 1, 7, 2, 5, 6]), (0x44d, [0, 1, 3, 4, 5, 6]), (0x455, [0, 1, 3, 7, 4, 5]), (0x455, [0, 1, 3, 7, 4, 6]), (0x455, [0, 1, 3, 7, 5, 6]), (0x44d, [0, 1, 7, 4, 5, 6]), (0x44d, [0, 2, 3, 4, 5, 6]), (0x4d, [0, 2, 3, 4, 5, 7]), (0x4d, [0, 2, 3, 4, 6, 7]), (0x4d, [0, 2, 3, 5, 6, 7]), (0x4b, [0, 2, 4, 5, 6, 7]), (0xb, [0, 4, 5, 6, 3, 7]), (0x3, [3, 1, 2, 4, 5, 6]), (0xd, [1, 3, 2, 7, 4, 5]), (0xd, [1, 3, 2, 7, 4, 6]), (0xd, [1, 3, 2, 7, 5, 6]), (0x1, [1, 7, 2, 4, 5, 6]), (0x3, [1, 3, 7, 4, 5, 6]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK214 : checkFootprintTags B214 6 tags214 = true := by decide +kernel
theorem labelsOK214 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags214 = true := by decide +kernel

theorem exact214_0 : taggedTail0 B214 tags214 = (194178028534465915001548800) := by
  decide +kernel

theorem exact214_1 : taggedTail1 B214 tags214 = (-113534291083154423444870400) := by
  decide +kernel

theorem exact214_2 : taggedTail2 B214 tags214 = (-68405231253600613718985600) := by
  decide +kernel

theorem exact214_3 : taggedTail3 B214 tags214 = (28761392952242407403308800) := by
  decide +kernel

theorem exact214_4 : taggedTail4 B214 tags214 = (0) := by
  decide +kernel

theorem taggedValue214 : taggedTail B214 tags214 = (40999899149953285241001600) := by
  unfold taggedTail
  rw [exact214_0, exact214_1, exact214_2, exact214_3, exact214_4]
  decide +kernel

end Erdos23Certificate87To88Core
