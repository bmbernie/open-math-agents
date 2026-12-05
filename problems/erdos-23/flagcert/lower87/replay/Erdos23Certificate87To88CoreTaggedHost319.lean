import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B319 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x19, 0x6, 0x6, 0x82, 0x2, 0x20]
def tags319 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x45e, [1, 2, 0, 3, 5, 6]), (0xce2, [1, 2, 5, 7, 0, 3]), (0x5e, [1, 2, 0, 3, 6, 7]), (0x45e, [1, 2, 0, 4, 5, 6]), (0xce2, [1, 2, 5, 7, 0, 4]), (0x5e, [1, 2, 0, 4, 6, 7]), (0x4a3, [1, 0, 5, 7, 2, 6]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x44d, [1, 5, 7, 0, 3, 4]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x44d, [1, 5, 7, 0, 3, 6]), (0x44d, [1, 5, 7, 0, 4, 6]), (0xb, [2, 0, 3, 4, 5, 6]), (0x44c, [2, 5, 7, 0, 3, 4]), (0xb, [2, 0, 3, 4, 6, 7]), (0x4c, [2, 5, 7, 0, 3, 6]), (0x4c, [2, 5, 7, 0, 4, 6]), (0x1, [5, 7, 0, 3, 4, 6]), (0x45e, [1, 2, 3, 4, 5, 6]), (0xce2, [1, 2, 5, 7, 3, 4]), (0x5e, [1, 2, 3, 4, 6, 7]), (0x4a3, [1, 3, 5, 7, 2, 6]), (0x4a3, [1, 4, 5, 7, 2, 6]), (0x44d, [1, 5, 7, 3, 4, 6]), (0x4c, [2, 5, 7, 3, 4, 6])]
theorem tagsOK319 : checkFootprintTags B319 6 tags319 = true := by decide +kernel
theorem labelsOK319 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags319 = true := by decide +kernel

theorem exact319_0 : taggedTail0 B319 tags319 = (-51837103520236855304323200) := by
  decide +kernel

theorem exact319_1 : taggedTail1 B319 tags319 = (-14013832376808183016252800) := by
  decide +kernel

theorem exact319_2 : taggedTail2 B319 tags319 = (93686933126184438143548800) := by
  decide +kernel

theorem exact319_3 : taggedTail3 B319 tags319 = (44660224010725768108224000) := by
  decide +kernel

theorem exact319_4 : taggedTail4 B319 tags319 = (19891002176922977612467200) := by
  decide +kernel

theorem taggedValue319 : taggedTail B319 tags319 = (92387223416788145543664000) := by
  unfold taggedTail
  rw [exact319_0, exact319_1, exact319_2, exact319_3, exact319_4]
  decide +kernel

end Erdos23Certificate87To88Core
