import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B316 : Matrix 8 := fromRows 8 #[0x6, 0x79, 0x19, 0x6, 0x6, 0x2, 0x2, 0x0]
def tags316 : List (RootTag 8) := [(0x4de, [1, 2, 0, 3, 4, 5]), (0x4de, [1, 2, 0, 3, 4, 6]), (0xde, [1, 2, 0, 3, 4, 7]), (0x45e, [1, 2, 0, 3, 5, 6]), (0x5e, [1, 2, 0, 3, 5, 7]), (0x5e, [1, 2, 0, 3, 6, 7]), (0x45e, [1, 2, 0, 4, 5, 6]), (0x5e, [1, 2, 0, 4, 5, 7]), (0x5e, [1, 2, 0, 4, 6, 7]), (0x4d, [1, 0, 2, 5, 6, 7]), (0x44b, [1, 0, 3, 4, 5, 6]), (0x4b, [1, 0, 3, 4, 5, 7]), (0x4b, [1, 0, 3, 4, 6, 7]), (0x4b, [1, 0, 3, 5, 6, 7]), (0x4b, [1, 0, 4, 5, 6, 7]), (0xb, [2, 0, 3, 4, 5, 6]), (0xb, [2, 0, 3, 4, 5, 7]), (0xb, [2, 0, 3, 4, 6, 7]), (0x3, [2, 0, 3, 5, 6, 7]), (0x3, [2, 0, 4, 5, 6, 7]), (0x0, [0, 3, 4, 5, 6, 7]), (0x45e, [1, 2, 3, 4, 5, 6]), (0x5e, [1, 2, 3, 4, 5, 7]), (0x5e, [1, 2, 3, 4, 6, 7]), (0x4d, [1, 3, 2, 5, 6, 7]), (0x4d, [1, 4, 2, 5, 6, 7]), (0x4b, [1, 3, 4, 5, 6, 7]), (0x3, [2, 3, 4, 5, 6, 7])]
theorem tagsOK316 : checkFootprintTags B316 6 tags316 = true := by decide +kernel
theorem labelsOK316 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags316 = true := by decide +kernel

theorem exact316_0 : taggedTail0 B316 tags316 = (27750672571497215332348800) := by
  decide +kernel

theorem exact316_1 : taggedTail1 B316 tags316 = (-23281400851576205232441600) := by
  decide +kernel

theorem exact316_2 : taggedTail2 B316 tags316 = (69008349282134073460646400) := by
  decide +kernel

theorem exact316_3 : taggedTail3 B316 tags316 = (8270128296422779025779200) := by
  decide +kernel

theorem exact316_4 : taggedTail4 B316 tags316 = (0) := by
  decide +kernel

theorem taggedValue316 : taggedTail B316 tags316 = (81747749298477862586332800) := by
  unfold taggedTail
  rw [exact316_0, exact316_1, exact316_2, exact316_3, exact316_4]
  decide +kernel

end Erdos23Certificate87To88Core
