import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B212 : Matrix 8 := fromRows 8 #[0x76, 0x9, 0x9, 0x6, 0x1, 0x1, 0x1, 0x0]
def tags212 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x45e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x45e, [0, 3, 1, 2, 5, 6]), (0x5e, [0, 3, 1, 2, 5, 7]), (0x5e, [0, 3, 1, 2, 6, 7]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0x4b, [0, 1, 2, 4, 6, 7]), (0x4b, [0, 1, 2, 5, 6, 7]), (0x44d, [0, 1, 3, 4, 5, 6]), (0x4d, [0, 1, 3, 4, 5, 7]), (0x4d, [0, 1, 3, 4, 6, 7]), (0x4d, [0, 1, 3, 5, 6, 7]), (0x4b, [0, 1, 4, 5, 6, 7]), (0x44d, [0, 2, 3, 4, 5, 6]), (0x4d, [0, 2, 3, 4, 5, 7]), (0x4d, [0, 2, 3, 4, 6, 7]), (0x4d, [0, 2, 3, 5, 6, 7]), (0x4b, [0, 2, 4, 5, 6, 7]), (0xb, [0, 4, 5, 6, 3, 7]), (0x3, [3, 1, 2, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x1, [1, 3, 4, 5, 6, 7]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK212 : checkFootprintTags B212 6 tags212 = true := by decide +kernel
theorem labelsOK212 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags212 = true := by decide +kernel

theorem exact212_0 : taggedTail0 B212 tags212 = (34831437319743996374352000) := by
  decide +kernel

theorem exact212_1 : taggedTail1 B212 tags212 = (-14252515835490638023910400) := by
  decide +kernel

theorem exact212_2 : taggedTail2 B212 tags212 = (7562249290872510859008000) := by
  decide +kernel

theorem exact212_3 : taggedTail3 B212 tags212 = (22244770584166501937923200) := by
  decide +kernel

theorem exact212_4 : taggedTail4 B212 tags212 = (0) := by
  decide +kernel

theorem taggedValue212 : taggedTail B212 tags212 = (50385941359292371147372800) := by
  unfold taggedTail
  rw [exact212_0, exact212_1, exact212_2, exact212_3, exact212_4]
  decide +kernel

end Erdos23Certificate87To88Core
