import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded66 : Array Nat := #[0xe, 0x11, 0x1, 0x1, 0x22, 0x10, 0x0, 0x0]
def V66 : Matrix 8 := fromRows 8 padded66

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue66Part0 : tail0 V66 = (139520496535307923553068800) := by
  decide +kernel

theorem tailValue66Part1 : tail1 V66 = (-100232494258456198280678400) := by
  decide +kernel

theorem tailValue66Part2 : tail2 V66 = (953826761866744024185600) := by
  decide +kernel

theorem tailValue66Part3 : tail3 V66 = (0) := by
  decide +kernel

theorem tailValue66Part4 : tail4 V66 = (0) := by
  decide +kernel

theorem tailValue66 : tail V66 = (40241829038718469296576000) := by
  unfold tail
  rw [tailValue66Part0, tailValue66Part1, tailValue66Part2, tailValue66Part3, tailValue66Part4]
  decide +kernel

end Erdos23Certificate87To88Core
