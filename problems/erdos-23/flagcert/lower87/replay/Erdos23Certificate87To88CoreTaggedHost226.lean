import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B226 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x46, 0x1, 0x1, 0x88, 0x40]
def tags226 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x49e, [0, 3, 1, 2, 6, 4]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x49e, [0, 3, 1, 2, 6, 5]), (0x5e, [0, 3, 1, 2, 5, 7]), (0xce2, [3, 0, 6, 7, 1, 2]), (0x4b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0x44c, [0, 6, 7, 1, 2, 4]), (0x44c, [0, 6, 7, 1, 2, 5]), (0x456, [0, 3, 1, 6, 4, 5]), (0x4d, [0, 1, 3, 4, 5, 7]), (0x4ac, [0, 6, 3, 1, 7, 4]), (0x4ac, [0, 6, 3, 1, 7, 5]), (0x44c, [0, 6, 7, 1, 4, 5]), (0x456, [0, 3, 2, 6, 4, 5]), (0x4d, [0, 2, 3, 4, 5, 7]), (0x4ac, [0, 6, 3, 2, 7, 4]), (0x4ac, [0, 6, 3, 2, 7, 5]), (0x44c, [0, 6, 7, 2, 4, 5]), (0x454, [0, 6, 3, 7, 4, 5]), (0xb, [3, 1, 2, 6, 4, 5]), (0x3, [3, 1, 2, 4, 5, 7]), (0x4d, [3, 6, 7, 1, 2, 4]), (0x4d, [3, 6, 7, 1, 2, 5]), (0x1, [6, 7, 1, 2, 4, 5]), (0xd, [3, 6, 7, 1, 4, 5]), (0xd, [3, 6, 7, 2, 4, 5])]
theorem tagsOK226 : checkFootprintTags B226 6 tags226 = true := by decide +kernel
theorem labelsOK226 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags226 = true := by decide +kernel

theorem exact226_0 : taggedTail0 B226 tags226 = (-95442554445655145257766400) := by
  decide +kernel

theorem exact226_1 : taggedTail1 B226 tags226 = (33227248796949534512572800) := by
  decide +kernel

theorem exact226_2 : taggedTail2 B226 tags226 = (7792014736826169627955200) := by
  decide +kernel

theorem exact226_3 : taggedTail3 B226 tags226 = (62678135583557555898672000) := by
  decide +kernel

theorem exact226_4 : taggedTail4 B226 tags226 = (22637618686753927954156800) := by
  decide +kernel

theorem taggedValue226 : taggedTail B226 tags226 = (30892463358432042735590400) := by
  unfold taggedTail
  rw [exact226_0, exact226_1, exact226_2, exact226_3, exact226_4]
  decide +kernel

end Erdos23Certificate87To88Core
