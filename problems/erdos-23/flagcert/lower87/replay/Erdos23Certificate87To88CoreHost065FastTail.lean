import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded65 : Array Nat := #[0xe, 0x11, 0x21, 0x1, 0x42, 0x4, 0x90, 0x40]
def V65 : Matrix 8 := fromRows 8 padded65

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue65Part0 : tail0 V65 = (0) := by
  decide +kernel

theorem tailValue65Part1 : tail1 V65 = (-94989922519293624951792000) := by
  decide +kernel

theorem tailValue65Part2 : tail2 V65 = (14011730276929891196923200) := by
  decide +kernel

theorem tailValue65Part3 : tail3 V65 = (47520963687535857560822400) := by
  decide +kernel

theorem tailValue65Part4 : tail4 V65 = (0) := by
  decide +kernel

theorem tailValue65 : tail V65 = (-33457228554827876194046400) := by
  unfold tail
  rw [tailValue65Part0, tailValue65Part1, tailValue65Part2, tailValue65Part3, tailValue65Part4]
  decide +kernel

end Erdos23Certificate87To88Core
