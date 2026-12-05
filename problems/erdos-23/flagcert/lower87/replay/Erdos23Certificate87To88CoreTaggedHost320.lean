import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B320 : Matrix 8 := fromRows 8 #[0x6, 0x39, 0x59, 0x6, 0x6, 0x2, 0x4, 0x0]
def tags320 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [2, 1, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x49e, [1, 2, 0, 3, 6, 5]), (0x5e, [1, 2, 0, 3, 5, 7]), (0x5e, [2, 1, 0, 3, 6, 7]), (0x49e, [1, 2, 0, 4, 6, 5]), (0x5e, [1, 2, 0, 4, 5, 7]), (0x5e, [2, 1, 0, 4, 6, 7]), (0x56, [1, 2, 0, 6, 5, 7]), (0x4b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0xb, [1, 0, 3, 4, 6, 7]), (0xb, [1, 0, 3, 5, 6, 7]), (0xb, [1, 0, 4, 5, 6, 7]), (0x4b, [2, 0, 3, 4, 6, 5]), (0xb, [2, 0, 3, 4, 5, 7]), (0x4b, [2, 0, 3, 4, 6, 7]), (0xb, [2, 0, 3, 6, 5, 7]), (0xb, [2, 0, 4, 6, 5, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x49e, [1, 2, 3, 4, 6, 5]), (0x5e, [1, 2, 3, 4, 5, 7]), (0x5e, [2, 1, 3, 4, 6, 7]), (0x56, [1, 2, 3, 6, 5, 7]), (0x56, [1, 2, 4, 6, 5, 7]), (0xb, [1, 3, 4, 5, 6, 7]), (0xb, [2, 3, 4, 6, 5, 7])]
theorem tagsOK320 : checkFootprintTags B320 6 tags320 = true := by decide +kernel
theorem labelsOK320 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags320 = true := by decide +kernel

theorem exact320_0 : taggedTail0 B320 tags320 = (-53479383716812942946592000) := by
  decide +kernel

theorem exact320_1 : taggedTail1 B320 tags320 = (95319036721294866807897600) := by
  decide +kernel

theorem exact320_2 : taggedTail2 B320 tags320 = (25925703263280112877452800) := by
  decide +kernel

theorem exact320_3 : taggedTail3 B320 tags320 = (40240231874549134027891200) := by
  decide +kernel

theorem exact320_4 : taggedTail4 B320 tags320 = (0) := by
  decide +kernel

theorem taggedValue320 : taggedTail B320 tags320 = (108005588142311170766649600) := by
  unfold taggedTail
  rw [exact320_0, exact320_1, exact320_2, exact320_3, exact320_4]
  decide +kernel

end Erdos23Certificate87To88Core
