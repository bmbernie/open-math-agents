import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded40 : Array Nat := #[0x3e, 0x41, 0x1, 0x1, 0x1, 0x1, 0x82, 0x40]
def V40 : Matrix 8 := fromRows 8 padded40

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue40Part0 : tail0 V40 = (-63292017075970814166182400) := by
  decide +kernel

theorem tailValue40Part1 : tail1 V40 = (28927432577223523959667200) := by
  decide +kernel

theorem tailValue40Part2 : tail2 V40 = (92663051804652888773971200) := by
  decide +kernel

theorem tailValue40Part3 : tail3 V40 = (0) := by
  decide +kernel

theorem tailValue40Part4 : tail4 V40 = (0) := by
  decide +kernel

theorem tailValue40 : tail V40 = (58298467305905598567456000) := by
  unfold tail
  rw [tailValue40Part0, tailValue40Part1, tailValue40Part2, tailValue40Part3, tailValue40Part4]
  decide +kernel

end Erdos23Certificate87To88Core
