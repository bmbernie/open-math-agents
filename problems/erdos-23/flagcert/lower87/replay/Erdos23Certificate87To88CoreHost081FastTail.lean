import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded81 : Array Nat := #[0x6, 0x9, 0x91, 0xa2, 0x44, 0x48, 0x30, 0xc]
def V81 : Matrix 8 := fromRows 8 padded81

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue81Part0 : tail0 V81 = (0) := by
  decide +kernel

theorem tailValue81Part1 : tail1 V81 = (-31856414788759030356499200) := by
  decide +kernel

theorem tailValue81Part2 : tail2 V81 = (29329312833650343120998400) := by
  decide +kernel

theorem tailValue81Part3 : tail3 V81 = (-33453276210307699115904000) := by
  decide +kernel

theorem tailValue81Part4 : tail4 V81 = (7089115242553204599091200) := by
  decide +kernel

theorem tailValue81 : tail V81 = (-28891262922863181752313600) := by
  unfold tail
  rw [tailValue81Part0, tailValue81Part1, tailValue81Part2, tailValue81Part3, tailValue81Part4]
  decide +kernel

end Erdos23Certificate87To88Core
