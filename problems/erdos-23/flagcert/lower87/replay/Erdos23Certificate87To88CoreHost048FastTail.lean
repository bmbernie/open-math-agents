import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded48 : Array Nat := #[0x1e, 0x21, 0x41, 0x1, 0x1, 0x82, 0x4, 0x20]
def V48 : Matrix 8 := fromRows 8 padded48

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue48Part0 : tail0 V48 = (2222247744091825321459200) := by
  decide +kernel

theorem tailValue48Part1 : tail1 V48 = (-5712459633827870304614400) := by
  decide +kernel

theorem tailValue48Part2 : tail2 V48 = (-3828725030412144543052800) := by
  decide +kernel

theorem tailValue48Part3 : tail3 V48 = (8828788254848806168051200) := by
  decide +kernel

theorem tailValue48Part4 : tail4 V48 = (0) := by
  decide +kernel

theorem tailValue48 : tail V48 = (1509851334700616641843200) := by
  unfold tail
  rw [tailValue48Part0, tailValue48Part1, tailValue48Part2, tailValue48Part3, tailValue48Part4]
  decide +kernel

end Erdos23Certificate87To88Core
