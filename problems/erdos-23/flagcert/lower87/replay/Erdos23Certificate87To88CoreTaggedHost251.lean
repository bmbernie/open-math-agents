import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B251 : Matrix 8 := fromRows 8 #[0x16, 0x9, 0x9, 0x26, 0x41, 0x8, 0x90, 0x40]
def tags251 : List (RootTag 8) := [(0x49e, [0, 3, 1, 2, 5, 4]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [3, 0, 1, 2, 5, 6]), (0x5e, [3, 0, 1, 2, 5, 7]), (0xce0, [0, 3, 6, 7, 1, 2]), (0x4d, [0, 4, 6, 1, 2, 5]), (0xb, [0, 1, 2, 4, 5, 7]), (0x456, [0, 6, 4, 7, 1, 2]), (0x4c, [0, 6, 7, 1, 2, 5]), (0x4ac, [3, 4, 0, 1, 6, 5]), (0x56, [0, 3, 1, 5, 4, 7]), (0x4ac, [1, 6, 4, 0, 7, 3]), (0x4a1, [1, 3, 6, 7, 5, 0]), (0x56, [0, 6, 4, 7, 1, 5]), (0x4ac, [3, 4, 0, 2, 6, 5]), (0x56, [0, 3, 2, 5, 4, 7]), (0x4ac, [2, 6, 4, 0, 7, 3]), (0x4a1, [2, 3, 6, 7, 5, 0]), (0x56, [0, 6, 4, 7, 2, 5]), (0x4a1, [4, 6, 3, 5, 7, 0]), (0x44c, [3, 4, 6, 1, 2, 5]), (0xb, [3, 1, 2, 5, 4, 7]), (0x454, [3, 6, 4, 7, 1, 2]), (0x44c, [3, 6, 7, 1, 2, 5]), (0x3, [6, 4, 7, 1, 2, 5]), (0x454, [3, 6, 4, 7, 1, 5]), (0x454, [3, 6, 4, 7, 2, 5])]
theorem tagsOK251 : checkFootprintTags B251 6 tags251 = true := by decide +kernel
theorem labelsOK251 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags251 = true := by decide +kernel

theorem exact251_0 : taggedTail0 B251 tags251 = (-16666754712142269882979200) := by
  decide +kernel

theorem exact251_1 : taggedTail1 B251 tags251 = (86072758111136038071744000) := by
  decide +kernel

theorem exact251_2 : taggedTail2 B251 tags251 = (14833751173293740854152000) := by
  decide +kernel

theorem exact251_3 : taggedTail3 B251 tags251 = (15316678261172272641638400) := by
  decide +kernel

theorem exact251_4 : taggedTail4 B251 tags251 = (-58912977694384252285574400) := by
  decide +kernel

theorem taggedValue251 : taggedTail B251 tags251 = (40643455139075529398980800) := by
  unfold taggedTail
  rw [exact251_0, exact251_1, exact251_2, exact251_3, exact251_4]
  decide +kernel

end Erdos23Certificate87To88Core
