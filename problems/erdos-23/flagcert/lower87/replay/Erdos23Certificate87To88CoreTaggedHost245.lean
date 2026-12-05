import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B245 : Matrix 8 := fromRows 8 #[0x16, 0x29, 0x9, 0x6, 0x41, 0x82, 0x10, 0x20]
def tags245 : List (RootTag 8) := [(0x4ad, [0, 1, 3, 2, 5, 4]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [1, 2, 0, 3, 5, 6]), (0xce2, [1, 2, 5, 7, 0, 3]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x4a3, [0, 1, 4, 6, 5, 2]), (0x456, [0, 5, 1, 7, 2, 4]), (0x4d, [0, 4, 6, 1, 2, 7]), (0x56, [0, 5, 1, 7, 2, 6]), (0x456, [1, 4, 0, 6, 3, 5]), (0x4a3, [1, 0, 5, 7, 4, 3]), (0x56, [1, 4, 0, 6, 3, 7]), (0x4d, [1, 5, 7, 0, 3, 6]), (0x4ac, [4, 5, 1, 0, 7, 6]), (0x56, [2, 4, 0, 6, 3, 5]), (0x4a1, [0, 2, 5, 7, 3, 4]), (0x56, [2, 4, 0, 6, 3, 7]), (0x4c, [2, 5, 7, 0, 3, 6]), (0x4a1, [0, 4, 5, 7, 6, 2]), (0x4c, [4, 5, 7, 0, 6, 3]), (0x4a1, [1, 3, 4, 6, 2, 5]), (0x56, [3, 5, 1, 7, 2, 4]), (0x4c, [3, 4, 6, 1, 2, 7]), (0x56, [3, 5, 1, 7, 2, 6]), (0x4c, [5, 4, 6, 1, 7, 2]), (0x4a1, [1, 5, 4, 6, 7, 3]), (0x4a0, [2, 4, 5, 7, 6, 3])]
theorem tagsOK245 : checkFootprintTags B245 6 tags245 = true := by decide +kernel
theorem labelsOK245 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags245 = true := by decide +kernel

theorem exact245_0 : taggedTail0 B245 tags245 = (0) := by
  decide +kernel

theorem exact245_1 : taggedTail1 B245 tags245 = (-5747829485747375982528000) := by
  decide +kernel

theorem exact245_2 : taggedTail2 B245 tags245 = (-26272526131194752315980800) := by
  decide +kernel

theorem exact245_3 : taggedTail3 B245 tags245 = (21285476320605759421968000) := by
  decide +kernel

theorem exact245_4 : taggedTail4 B245 tags245 = (27309664205137628887334400) := by
  decide +kernel

theorem taggedValue245 : taggedTail B245 tags245 = (16574784908801260010793600) := by
  unfold taggedTail
  rw [exact245_0, exact245_1, exact245_2, exact245_3, exact245_4]
  decide +kernel

end Erdos23Certificate87To88Core
