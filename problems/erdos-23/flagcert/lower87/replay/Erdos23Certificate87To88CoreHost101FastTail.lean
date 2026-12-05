import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded101 : Array Nat := #[0x6, 0x49, 0x51, 0x22, 0x24, 0x98, 0x6, 0x20]
def V101 : Matrix 8 := fromRows 8 padded101

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue101Part0 : tail0 V101 = (23936439696531338595494400) := by
  decide +kernel

theorem tailValue101Part1 : tail1 V101 = (42830730240411150331948800) := by
  decide +kernel

theorem tailValue101Part2 : tail2 V101 = (-133263786964836904788182400) := by
  decide +kernel

theorem tailValue101Part3 : tail3 V101 = (7642065946780276660454400) := by
  decide +kernel

theorem tailValue101Part4 : tail4 V101 = (92551185380503363660012800) := by
  decide +kernel

theorem tailValue101 : tail V101 = (33696634299389224459728000) := by
  unfold tail
  rw [tailValue101Part0, tailValue101Part1, tailValue101Part2, tailValue101Part3, tailValue101Part4]
  decide +kernel

end Erdos23Certificate87To88Core
