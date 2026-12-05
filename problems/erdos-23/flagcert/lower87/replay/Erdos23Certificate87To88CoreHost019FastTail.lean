import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded19 : Array Nat := #[0x32, 0x41, 0x8, 0x4, 0x1, 0x1, 0x82, 0x40]
def V19 : Matrix 8 := fromRows 8 padded19

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue19Part0 : tail0 V19 = (-83206733854768141335244800) := by
  decide +kernel

theorem tailValue19Part1 : tail1 V19 = (-89522081243960417201836800) := by
  decide +kernel

theorem tailValue19Part2 : tail2 V19 = (147840485279037860747779200) := by
  decide +kernel

theorem tailValue19Part3 : tail3 V19 = (46238231297283044555088000) := by
  decide +kernel

theorem tailValue19Part4 : tail4 V19 = (0) := by
  decide +kernel

theorem tailValue19 : tail V19 = (21349901477592346765785600) := by
  unfold tail
  rw [tailValue19Part0, tailValue19Part1, tailValue19Part2, tailValue19Part3, tailValue19Part4]
  decide +kernel

end Erdos23Certificate87To88Core
