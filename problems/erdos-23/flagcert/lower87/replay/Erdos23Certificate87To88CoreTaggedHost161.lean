import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B161 : Matrix 8 := fromRows 8 #[0x6, 0xe9, 0x71, 0x12, 0xc, 0x6, 0x6, 0x2]
def tags161 : List (RootTag 8) := [(0xcec, [1, 2, 4, 3, 0, 5]), (0xcec, [1, 2, 4, 3, 0, 6]), (0x4ec, [1, 2, 4, 3, 0, 7]), (0x4de, [1, 2, 0, 5, 6, 3]), (0x45e, [1, 2, 0, 5, 3, 7]), (0x45e, [1, 2, 0, 6, 3, 7]), (0x4de, [2, 1, 0, 5, 6, 4]), (0x49e, [1, 2, 0, 5, 4, 7]), (0x49e, [1, 2, 0, 6, 4, 7]), (0x4de, [1, 2, 0, 5, 6, 7]), (0x44d, [1, 3, 4, 0, 5, 6]), (0x44d, [1, 3, 4, 0, 5, 7]), (0x44d, [1, 3, 4, 0, 6, 7]), (0x44b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 5, 6, 7, 4]), (0x44d, [2, 4, 3, 0, 5, 6]), (0x4d, [2, 4, 3, 0, 5, 7]), (0x4d, [2, 4, 3, 0, 6, 7]), (0xb, [2, 0, 5, 6, 3, 7]), (0x4b, [2, 0, 4, 5, 6, 7]), (0x1, [3, 4, 0, 5, 6, 7]), (0xcec, [1, 2, 4, 3, 5, 6]), (0x4ec, [1, 2, 4, 3, 5, 7]), (0x4ec, [1, 2, 4, 3, 6, 7]), (0x45e, [1, 2, 5, 6, 3, 7]), (0x49e, [1, 2, 5, 6, 4, 7]), (0x44d, [1, 3, 4, 5, 6, 7]), (0x4d, [2, 4, 3, 5, 6, 7])]
theorem tagsOK161 : checkFootprintTags B161 6 tags161 = true := by decide +kernel
theorem labelsOK161 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags161 = true := by decide +kernel

theorem exact161_0 : taggedTail0 B161 tags161 = (-20701928512853610826348800) := by
  decide +kernel

theorem exact161_1 : taggedTail1 B161 tags161 = (72808071420577848403996800) := by
  decide +kernel

theorem exact161_2 : taggedTail2 B161 tags161 = (44905434446720719167609600) := by
  decide +kernel

theorem exact161_3 : taggedTail3 B161 tags161 = (-43081683730693075153468800) := by
  decide +kernel

theorem exact161_4 : taggedTail4 B161 tags161 = (6138740444654010344774400) := by
  decide +kernel

theorem taggedValue161 : taggedTail B161 tags161 = (60068634068405891936563200) := by
  unfold taggedTail
  rw [exact161_0, exact161_1, exact161_2, exact161_3, exact161_4]
  decide +kernel

end Erdos23Certificate87To88Core
