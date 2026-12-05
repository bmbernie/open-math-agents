import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B336 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x79, 0x6, 0x6, 0x6, 0x6, 0x0]
def tags336 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0xcde, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0xcde, [1, 2, 0, 3, 5, 6]), (0xde, [1, 2, 0, 3, 5, 7]), (0xde, [1, 2, 0, 3, 6, 7]), (0xcde, [1, 2, 0, 4, 5, 6]), (0xde, [1, 2, 0, 4, 5, 7]), (0xde, [1, 2, 0, 4, 6, 7]), (0xde, [1, 2, 0, 5, 6, 7]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 4, 5, 6, 7]), (0x44b, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 5, 7]), (0x4b, [2, 0, 3, 4, 6, 7]), (0x4b, [2, 0, 3, 5, 6, 7]), (0x4b, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0xcde, [1, 2, 3, 4, 5, 6]), (0xde, [1, 2, 3, 4, 5, 7]), (0xde, [1, 2, 3, 4, 6, 7]), (0xde, [1, 2, 3, 5, 6, 7]), (0xde, [1, 2, 4, 5, 6, 7]), (0x4b, [1, 3, 4, 5, 6, 7]), (0x4b, [2, 3, 4, 5, 6, 7])]
theorem tagsOK336 : checkFootprintTags B336 6 tags336 = true := by decide +kernel
theorem labelsOK336 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags336 = true := by decide +kernel

theorem exact336_0 : taggedTail0 B336 tags336 = (0) := by
  decide +kernel

theorem exact336_1 : taggedTail1 B336 tags336 = (-375719071801251747881088000) := by
  decide +kernel

theorem exact336_2 : taggedTail2 B336 tags336 = (373851454029795831594124800) := by
  decide +kernel

theorem exact336_3 : taggedTail3 B336 tags336 = (0) := by
  decide +kernel

theorem exact336_4 : taggedTail4 B336 tags336 = (-135649718458560000000000000) := by
  decide +kernel

theorem taggedValue336 : taggedTail B336 tags336 = (-137517336230015916286963200) := by
  unfold taggedTail
  rw [exact336_0, exact336_1, exact336_2, exact336_3, exact336_4]
  decide +kernel

end Erdos23Certificate87To88Core
