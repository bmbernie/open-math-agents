import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B335 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x39, 0x6, 0x6, 0x6, 0x82, 0x40]
def tags335 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x4de, [1, 2, 0, 3, 5, 6]), (0xde, [1, 2, 0, 3, 5, 7]), (0xce2, [1, 2, 6, 7, 0, 3]), (0x4de, [1, 2, 0, 4, 5, 6]), (0xde, [1, 2, 0, 4, 5, 7]), (0xce2, [1, 2, 6, 7, 0, 4]), (0xce2, [1, 2, 6, 7, 0, 5]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x44d, [1, 6, 7, 0, 3, 4]), (0x44d, [1, 6, 7, 0, 3, 5]), (0x44d, [1, 6, 7, 0, 4, 5]), (0x4b, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 5, 7]), (0x44c, [2, 6, 7, 0, 3, 4]), (0x44c, [2, 6, 7, 0, 3, 5]), (0x44c, [2, 6, 7, 0, 4, 5]), (0x1, [6, 7, 0, 3, 4, 5]), (0x4de, [1, 2, 3, 4, 5, 6]), (0xde, [1, 2, 3, 4, 5, 7]), (0xce2, [1, 2, 6, 7, 3, 4]), (0xce2, [1, 2, 6, 7, 3, 5]), (0xce2, [1, 2, 6, 7, 4, 5]), (0x44d, [1, 6, 7, 3, 4, 5]), (0x44c, [2, 6, 7, 3, 4, 5])]
theorem tagsOK335 : checkFootprintTags B335 6 tags335 = true := by decide +kernel
theorem labelsOK335 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags335 = true := by decide +kernel

theorem exact335_0 : taggedTail0 B335 tags335 = (-36281958946332215878886400) := by
  decide +kernel

theorem exact335_1 : taggedTail1 B335 tags335 = (-34941582780030062671651200) := by
  decide +kernel

theorem exact335_2 : taggedTail2 B335 tags335 = (-118514677853100665914617600) := by
  decide +kernel

theorem exact335_3 : taggedTail3 B335 tags335 = (-129625283981647617263193600) := by
  decide +kernel

theorem exact335_4 : taggedTail4 B335 tags335 = (471308586082958619165657600) := by
  decide +kernel

theorem taggedValue335 : taggedTail B335 tags335 = (151945082521848057437308800) := by
  unfold taggedTail
  rw [exact335_0, exact335_1, exact335_2, exact335_3, exact335_4]
  decide +kernel

end Erdos23Certificate87To88Core
