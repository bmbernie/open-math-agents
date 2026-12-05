import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B321 : Matrix 8 := fromRows 8 #[0x6, 0x39, 0x59, 0x6, 0x6, 0x82, 0x4, 0x20]
def tags321 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [2, 1, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x49e, [1, 2, 0, 3, 6, 5]), (0xce2, [1, 2, 5, 7, 0, 3]), (0x5e, [2, 1, 0, 3, 6, 7]), (0x49e, [1, 2, 0, 4, 6, 5]), (0xce2, [1, 2, 5, 7, 0, 4]), (0x5e, [2, 1, 0, 4, 6, 7]), (0x4ac, [2, 5, 1, 0, 7, 6]), (0x4b, [1, 0, 3, 4, 5, 6]), (0x44d, [1, 5, 7, 0, 3, 4]), (0xb, [1, 0, 3, 4, 6, 7]), (0x4d, [1, 5, 7, 0, 3, 6]), (0x4d, [1, 5, 7, 0, 4, 6]), (0x4b, [2, 0, 3, 4, 6, 5]), (0x44c, [2, 5, 7, 0, 3, 4]), (0x4b, [2, 0, 3, 4, 6, 7]), (0x44c, [2, 5, 7, 0, 3, 6]), (0x44c, [2, 5, 7, 0, 4, 6]), (0x1, [5, 7, 0, 3, 4, 6]), (0x49e, [1, 2, 3, 4, 6, 5]), (0xce2, [1, 2, 5, 7, 3, 4]), (0x5e, [2, 1, 3, 4, 6, 7]), (0x4ac, [2, 5, 1, 3, 7, 6]), (0x4ac, [2, 5, 1, 4, 7, 6]), (0x4d, [1, 5, 7, 3, 4, 6]), (0x44c, [2, 5, 7, 3, 4, 6])]
theorem tagsOK321 : checkFootprintTags B321 6 tags321 = true := by decide +kernel
theorem labelsOK321 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags321 = true := by decide +kernel

theorem exact321_0 : taggedTail0 B321 tags321 = (-42810402108435412437014400) := by
  decide +kernel

theorem exact321_1 : taggedTail1 B321 tags321 = (-18045438886336044574252800) := by
  decide +kernel

theorem exact321_2 : taggedTail2 B321 tags321 = (47033758990410602907628800) := by
  decide +kernel

theorem exact321_3 : taggedTail3 B321 tags321 = (51857468661678392625465600) := by
  decide +kernel

theorem exact321_4 : taggedTail4 B321 tags321 = (66640571452567941452236800) := by
  decide +kernel

theorem taggedValue321 : taggedTail B321 tags321 = (104675958109885479974064000) := by
  unfold taggedTail
  rw [exact321_0, exact321_1, exact321_2, exact321_3, exact321_4]
  decide +kernel

end Erdos23Certificate87To88Core
