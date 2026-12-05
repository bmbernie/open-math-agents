import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B202 : Matrix 8 := fromRows 8 #[0xc6, 0x9, 0x9, 0x6, 0x20, 0x10, 0x1, 0x1]
def tags202 : List (RootTag 8) := [(0xce0, [0, 3, 4, 5, 1, 2]), (0x5e, [0, 3, 1, 2, 6, 4]), (0x5e, [0, 3, 1, 2, 7, 4]), (0x5e, [0, 3, 1, 2, 6, 5]), (0x5e, [0, 3, 1, 2, 7, 5]), (0x45e, [0, 3, 1, 2, 6, 7]), (0x44c, [0, 4, 5, 1, 2, 6]), (0x44c, [0, 4, 5, 1, 2, 7]), (0x4b, [0, 1, 2, 6, 7, 4]), (0x4b, [0, 1, 2, 6, 7, 5]), (0x4a1, [0, 1, 4, 5, 3, 6]), (0x4a1, [0, 1, 4, 5, 3, 7]), (0x4d, [0, 1, 3, 6, 7, 4]), (0x4d, [0, 1, 3, 6, 7, 5]), (0x44c, [0, 4, 5, 1, 6, 7]), (0x4a1, [0, 2, 4, 5, 3, 6]), (0x4a1, [0, 2, 4, 5, 3, 7]), (0x4d, [0, 2, 3, 6, 7, 4]), (0x4d, [0, 2, 3, 6, 7, 5]), (0x44c, [0, 4, 5, 2, 6, 7]), (0x4c, [0, 4, 5, 6, 7, 3]), (0x4c, [3, 4, 5, 1, 2, 6]), (0x4c, [3, 4, 5, 1, 2, 7]), (0x3, [3, 1, 2, 4, 6, 7]), (0x3, [3, 1, 2, 5, 6, 7]), (0x1, [4, 5, 1, 2, 6, 7]), (0xc, [1, 4, 5, 3, 6, 7]), (0xc, [2, 4, 5, 3, 6, 7])]
theorem tagsOK202 : checkFootprintTags B202 6 tags202 = true := by decide +kernel
theorem labelsOK202 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags202 = true := by decide +kernel

theorem exact202_0 : taggedTail0 B202 tags202 = (-105631637866480509590592000) := by
  decide +kernel

theorem exact202_1 : taggedTail1 B202 tags202 = (128765863677806465492448000) := by
  decide +kernel

theorem exact202_2 : taggedTail2 B202 tags202 = (-187106790520315386740928000) := by
  decide +kernel

theorem exact202_3 : taggedTail3 B202 tags202 = (88504044081758179591564800) := by
  decide +kernel

theorem exact202_4 : taggedTail4 B202 tags202 = (91245045479932433527948800) := by
  decide +kernel

theorem taggedValue202 : taggedTail B202 tags202 = (15776524852701182280441600) := by
  unfold taggedTail
  rw [exact202_0, exact202_1, exact202_2, exact202_3, exact202_4]
  decide +kernel

end Erdos23Certificate87To88Core
