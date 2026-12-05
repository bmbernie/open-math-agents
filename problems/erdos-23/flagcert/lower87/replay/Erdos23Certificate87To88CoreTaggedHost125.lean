import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B125 : Matrix 8 := fromRows 8 #[0x26, 0x49, 0x11, 0x12, 0xc, 0x81, 0x2, 0x20]
def tags125 : List (RootTag 8) := [(0x4ec, [0, 3, 4, 2, 1, 5]), (0x4ec, [1, 2, 4, 3, 0, 6]), (0xec, [0, 3, 4, 2, 1, 7]), (0x455, [0, 1, 3, 6, 2, 5]), (0x4a3, [0, 1, 5, 7, 3, 2]), (0x4d, [1, 0, 2, 3, 6, 7]), (0x4a3, [0, 1, 2, 4, 6, 5]), (0x4a3, [0, 2, 5, 7, 4, 1]), (0x56, [1, 2, 0, 4, 6, 7]), (0x4a3, [0, 1, 5, 7, 6, 2]), (0x4a3, [1, 0, 3, 4, 5, 6]), (0x4ac, [3, 5, 0, 1, 7, 4]), (0x4d, [1, 3, 4, 0, 6, 7]), (0x456, [1, 5, 0, 7, 3, 6]), (0x56, [1, 5, 0, 7, 6, 4]), (0x56, [0, 4, 2, 3, 5, 6]), (0x4ac, [4, 5, 0, 2, 7, 3]), (0xd, [2, 4, 3, 0, 6, 7]), (0xd, [0, 5, 7, 2, 3, 6]), (0x56, [2, 5, 0, 7, 4, 6]), (0x4c, [5, 3, 4, 0, 7, 6]), (0x56, [1, 4, 3, 2, 6, 5]), (0x4a1, [3, 4, 5, 7, 2, 1]), (0x56, [1, 4, 3, 2, 6, 7]), (0x4c, [1, 5, 7, 3, 6, 2]), (0x4a0, [1, 2, 5, 7, 4, 6]), (0x4a1, [1, 3, 5, 7, 4, 6]), (0x4c, [4, 5, 7, 2, 3, 6])]
theorem tagsOK125 : checkFootprintTags B125 6 tags125 = true := by decide +kernel
theorem labelsOK125 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags125 = true := by decide +kernel

theorem exact125_0 : taggedTail0 B125 tags125 = (0) := by
  decide +kernel

theorem exact125_1 : taggedTail1 B125 tags125 = (-12785098239005812129468800) := by
  decide +kernel

theorem exact125_2 : taggedTail2 B125 tags125 = (37534434987452093912678400) := by
  decide +kernel

theorem exact125_3 : taggedTail3 B125 tags125 = (-32576208513720277159380000) := by
  decide +kernel

theorem exact125_4 : taggedTail4 B125 tags125 = (29756641772190341233152000) := by
  decide +kernel

theorem taggedValue125 : taggedTail B125 tags125 = (21929770006916345856981600) := by
  unfold taggedTail
  rw [exact125_0, exact125_1, exact125_2, exact125_3, exact125_4]
  decide +kernel

end Erdos23Certificate87To88Core
