import Erdos23Certificate87To88CoreTaggedTailData
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate87To88Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 14000

def B232 : Matrix 8 := fromRows 8 #[0xb6, 0x9, 0x9, 0x6, 0x41, 0x41, 0x30, 0x1]
def tags232 : List (RootTag 8) := [(0x45e, [0, 3, 1, 2, 4, 5]), (0xce2, [0, 3, 4, 6, 1, 2]), (0x45e, [0, 3, 1, 2, 4, 7]), (0xce2, [0, 3, 5, 6, 1, 2]), (0x45e, [0, 3, 1, 2, 5, 7]), (0x5e, [0, 3, 1, 2, 7, 6]), (0x45e, [0, 6, 4, 5, 1, 2]), (0x44b, [0, 1, 2, 4, 5, 7]), (0x44d, [0, 4, 6, 1, 2, 7]), (0x44d, [0, 5, 6, 1, 2, 7]), (0xce2, [0, 6, 1, 3, 4, 5]), (0x44d, [0, 1, 3, 4, 5, 7]), (0x4a3, [0, 1, 4, 6, 3, 7]), (0x4a3, [0, 1, 5, 6, 3, 7]), (0x45e, [0, 6, 4, 5, 1, 7]), (0xce2, [0, 6, 2, 3, 4, 5]), (0x44d, [0, 2, 3, 4, 5, 7]), (0x4a3, [0, 2, 4, 6, 3, 7]), (0x4a3, [0, 2, 5, 6, 3, 7]), (0x45e, [0, 6, 4, 5, 2, 7]), (0x5e, [0, 6, 4, 5, 7, 3]), (0x454, [3, 6, 4, 5, 1, 2]), (0x3, [3, 1, 2, 4, 5, 7]), (0x4c, [3, 4, 6, 1, 2, 7]), (0x4c, [3, 5, 6, 1, 2, 7]), (0x3, [6, 4, 5, 1, 2, 7]), (0x4c, [6, 1, 3, 4, 5, 7]), (0x4c, [6, 2, 3, 4, 5, 7])]
theorem tagsOK232 : checkFootprintTags B232 6 tags232 = true := by decide +kernel
theorem labelsOK232 : checkTagLabels Erdos23Certificate103R1H8Core.models6 tags232 = true := by decide +kernel

theorem exact232_0 : taggedTail0 B232 tags232 = (-42141467179113434862796800) := by
  decide +kernel

theorem exact232_1 : taggedTail1 B232 tags232 = (60903423239903365022553600) := by
  decide +kernel

theorem exact232_2 : taggedTail2 B232 tags232 = (-89020124471468905458950400) := by
  decide +kernel

theorem exact232_3 : taggedTail3 B232 tags232 = (122249134013164068683808000) := by
  decide +kernel

theorem exact232_4 : taggedTail4 B232 tags232 = (12080643894170300583014400) := by
  decide +kernel

theorem taggedValue232 : taggedTail B232 tags232 = (64071609496655393967628800) := by
  unfold taggedTail
  rw [exact232_0, exact232_1, exact232_2, exact232_3, exact232_4]
  decide +kernel

end Erdos23Certificate87To88Core
