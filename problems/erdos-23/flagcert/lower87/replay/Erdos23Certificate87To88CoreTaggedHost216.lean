import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B216 : Matrix 8 := fromRows 8 #[0x76, 0x9, 0x9, 0x6, 0x81, 0x1, 0x1, 0x10]
def tags216 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0x45e, [0, 3, 1, 2, 4, 6]), (0xce2, [0, 3, 4, 7, 1, 2]), (0x45e, [0, 3, 1, 2, 5, 6]), (0x5e, [0, 3, 1, 2, 5, 7]), (0x5e, [0, 3, 1, 2, 6, 7]), (0x44b, [0, 1, 2, 4, 5, 6]), (0x44d, [0, 4, 7, 1, 2, 5]), (0x44d, [0, 4, 7, 1, 2, 6]), (0x4b, [0, 1, 2, 5, 6, 7]), (0x44d, [0, 1, 3, 4, 5, 6]), (0x4a3, [0, 1, 4, 7, 3, 5]), (0x4a3, [0, 1, 4, 7, 3, 6]), (0x4d, [0, 1, 3, 5, 6, 7]), (0x44d, [0, 4, 7, 1, 5, 6]), (0x44d, [0, 2, 3, 4, 5, 6]), (0x4a3, [0, 2, 4, 7, 3, 5]), (0x4a3, [0, 2, 4, 7, 3, 6]), (0x4d, [0, 2, 3, 5, 6, 7]), (0x44d, [0, 4, 7, 2, 5, 6]), (0x4d, [0, 4, 7, 5, 6, 3]), (0x3, [3, 1, 2, 4, 5, 6]), (0x4c, [3, 4, 7, 1, 2, 5]), (0x4c, [3, 4, 7, 1, 2, 6]), (0x3, [3, 1, 2, 5, 6, 7]), (0x1, [4, 7, 1, 2, 5, 6]), (0xc, [1, 4, 7, 3, 5, 6]), (0xc, [2, 4, 7, 3, 5, 6])]
theorem tagsOK216 : checkFootprintTags B216 6 tags216 = true := by decide +kernel
theorem labelsOK216 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags216 = true := by decide +kernel

theorem exact216_0 : taggedTail0 B216 tags216 = (-116565358356627991820438400) := by
  decide +kernel

theorem exact216_1 : taggedTail1 B216 tags216 = (104728566892015231334956800) := by
  decide +kernel

theorem exact216_2 : taggedTail2 B216 tags216 = (-62717015622909029033107200) := by
  decide +kernel

theorem exact216_3 : taggedTail3 B216 tags216 = (106453925828925946795843200) := by
  decide +kernel

theorem exact216_4 : taggedTail4 B216 tags216 = (9314945477252814703622400) := by
  decide +kernel

theorem taggedValue216 : taggedTail B216 tags216 = (41215064218656971980876800) := by
  unfold taggedTail
  rw [exact216_0, exact216_1, exact216_2, exact216_3, exact216_4]
  decide +kernel

end Erdos23Certificate87To88Core
