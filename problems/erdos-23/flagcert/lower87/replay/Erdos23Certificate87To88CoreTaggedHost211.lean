import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B211 : Matrix 8 := fromRows 8 #[0x36, 0x9, 0x9, 0x6, 0x1, 0x1, 0x0, 0x0]
def tags211 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x5e, [0, 3, 1, 2, 4, 6]), (0x5e, [0, 3, 1, 2, 4, 7]), (0x5e, [0, 3, 1, 2, 5, 6]), (0x5e, [0, 3, 1, 2, 5, 7]), (0x1e, [0, 3, 1, 2, 6, 7]), (0x4b, [0, 1, 2, 4, 5, 6]), (0x4b, [0, 1, 2, 4, 5, 7]), (0xb, [0, 1, 2, 4, 6, 7]), (0xb, [0, 1, 2, 5, 6, 7]), (0x4d, [0, 1, 3, 4, 5, 6]), (0x4d, [0, 1, 3, 4, 5, 7]), (0xd, [0, 1, 3, 4, 6, 7]), (0xd, [0, 1, 3, 5, 6, 7]), (0xb, [0, 1, 4, 5, 6, 7]), (0x4d, [0, 2, 3, 4, 5, 6]), (0x4d, [0, 2, 3, 4, 5, 7]), (0xd, [0, 2, 3, 4, 6, 7]), (0xd, [0, 2, 3, 5, 6, 7]), (0xb, [0, 2, 4, 5, 6, 7]), (0x3, [0, 4, 5, 3, 6, 7]), (0x3, [3, 1, 2, 4, 5, 6]), (0x3, [3, 1, 2, 4, 5, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x0, [1, 2, 4, 5, 6, 7]), (0x1, [1, 3, 4, 5, 6, 7]), (0x1, [2, 3, 4, 5, 6, 7])]
theorem tagsOK211 : checkFootprintTags B211 6 tags211 = true := by decide +kernel
theorem labelsOK211 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags211 = true := by decide +kernel

theorem exact211_0 : taggedTail0 B211 tags211 = (51170367213820105273862400) := by
  decide +kernel

theorem exact211_1 : taggedTail1 B211 tags211 = (-33499613456805393276940800) := by
  decide +kernel

theorem exact211_2 : taggedTail2 B211 tags211 = (0) := by
  decide +kernel

theorem exact211_3 : taggedTail3 B211 tags211 = (7800483053523522921292800) := by
  decide +kernel

theorem exact211_4 : taggedTail4 B211 tags211 = (0) := by
  decide +kernel

theorem taggedValue211 : taggedTail B211 tags211 = (25471236810538234918214400) := by
  unfold taggedTail
  rw [exact211_0, exact211_1, exact211_2, exact211_3, exact211_4]
  decide +kernel

end Erdos23Certificate87To88Core
