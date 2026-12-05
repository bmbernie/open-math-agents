import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B333 : Matrix 8 := fromRows 8 #[0x6, 0xf9, 0x39, 0x6, 0x6, 0x6, 0x2, 0x2]
def tags333 : List (RootTag 8) := [(0xcde, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0x4de, [1, 2, 0, 3, 4, 7]), (0x4de, [1, 2, 0, 3, 5, 6]), (0x4de, [1, 2, 0, 3, 5, 7]), (0x45e, [1, 2, 0, 3, 6, 7]), (0x4de, [1, 2, 0, 4, 5, 6]), (0x4de, [1, 2, 0, 4, 5, 7]), (0x45e, [1, 2, 0, 4, 6, 7]), (0x45e, [1, 2, 0, 5, 6, 7]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x44b, [1, 0, 3, 4, 5, 7]), (0x44b, [1, 0, 3, 4, 6, 7]), (0x44b, [1, 0, 3, 5, 6, 7]), (0x44b, [1, 0, 4, 5, 6, 7]), (0x4b, [2, 0, 3, 4, 5, 6]), (0x4b, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0xb, [2, 0, 3, 5, 6, 7]), (0xb, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x4de, [1, 2, 3, 4, 5, 6]), (0x4de, [1, 2, 3, 4, 5, 7]), (0x45e, [1, 2, 3, 4, 6, 7]), (0x45e, [1, 2, 3, 5, 6, 7]), (0x45e, [1, 2, 4, 5, 6, 7]), (0x44b, [1, 3, 4, 5, 6, 7]), (0xb, [2, 3, 4, 5, 6, 7])]
theorem tagsOK333 : checkFootprintTags B333 6 tags333 = true := by decide +kernel
theorem labelsOK333 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags333 = true := by decide +kernel

theorem exact333_0 : taggedTail0 B333 tags333 = (-70806167841035500935552000) := by
  decide +kernel

theorem exact333_1 : taggedTail1 B333 tags333 = (83731770763375403880403200) := by
  decide +kernel

theorem exact333_2 : taggedTail2 B333 tags333 = (-139296721558491869129280000) := by
  decide +kernel

theorem exact333_3 : taggedTail3 B333 tags333 = (243929459083662681181977600) := by
  decide +kernel

theorem exact333_4 : taggedTail4 B333 tags333 = (-6256025812512000000000000) := by
  decide +kernel

theorem taggedValue333 : taggedTail B333 tags333 = (111302314634998714997548800) := by
  unfold taggedTail
  rw [exact333_0, exact333_1, exact333_2, exact333_3, exact333_4]
  decide +kernel

end Erdos23Certificate87To88Core
