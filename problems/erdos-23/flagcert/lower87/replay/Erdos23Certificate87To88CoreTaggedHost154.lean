import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B154 : Matrix 8 := fromRows 8 #[0x6, 0xe9, 0x31, 0x12, 0xc, 0x6, 0x2, 0x2]
def tags154 : List (RootTag 8) := [(0xcec, [1, 2, 4, 3, 0, 5]), (0x4ec, [1, 2, 4, 3, 0, 6]), (0x4ec, [1, 2, 4, 3, 0, 7]), (0x45e, [1, 2, 0, 5, 3, 6]), (0x45e, [1, 2, 0, 5, 3, 7]), (0x44d, [1, 0, 2, 3, 6, 7]), (0x49e, [1, 2, 0, 5, 4, 6]), (0x49e, [1, 2, 0, 5, 4, 7]), (0x456, [1, 2, 0, 4, 6, 7]), (0x45e, [1, 2, 0, 5, 6, 7]), (0x44d, [1, 3, 4, 0, 5, 6]), (0x44d, [1, 3, 4, 0, 5, 7]), (0x44d, [1, 3, 4, 0, 6, 7]), (0x44b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 5, 6, 7, 4]), (0x4d, [2, 4, 3, 0, 5, 6]), (0x4d, [2, 4, 3, 0, 5, 7]), (0xd, [2, 4, 3, 0, 6, 7]), (0x3, [2, 0, 5, 3, 6, 7]), (0xb, [2, 0, 4, 5, 6, 7]), (0x1, [3, 4, 0, 5, 6, 7]), (0x4ec, [1, 2, 4, 3, 5, 6]), (0x4ec, [1, 2, 4, 3, 5, 7]), (0x456, [1, 4, 3, 2, 6, 7]), (0x44d, [1, 5, 2, 3, 6, 7]), (0x456, [1, 2, 5, 4, 6, 7]), (0x44d, [1, 3, 4, 5, 6, 7]), (0xd, [2, 4, 3, 5, 6, 7])]
theorem tagsOK154 : checkFootprintTags B154 6 tags154 = true := by decide +kernel
theorem labelsOK154 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags154 = true := by decide +kernel

theorem exact154_0 : taggedTail0 B154 tags154 = (-87053547896304657772963200) := by
  decide +kernel

theorem exact154_1 : taggedTail1 B154 tags154 = (17179180631640521655177600) := by
  decide +kernel

theorem exact154_2 : taggedTail2 B154 tags154 = (32147579831862475188249600) := by
  decide +kernel

theorem exact154_3 : taggedTail3 B154 tags154 = (5647307578428623202259200) := by
  decide +kernel

theorem exact154_4 : taggedTail4 B154 tags154 = (66959523155463780885580800) := by
  decide +kernel

theorem taggedValue154 : taggedTail B154 tags154 = (34880043301090743158304000) := by
  unfold taggedTail
  rw [exact154_0, exact154_1, exact154_2, exact154_3, exact154_4]
  decide +kernel

end Erdos23Certificate87To88Core
