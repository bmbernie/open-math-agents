import Erdos23Certificate87To88CoreTailData

namespace Erdos23Certificate87To88Core
open Erd23Core

def padded64 : Array Nat := #[0xe, 0x11, 0x21, 0x1, 0x42, 0x84, 0x10, 0x20]
def V64 : Matrix 8 := fromRows 8 padded64

set_option maxRecDepth 16500
set_option maxHeartbeats 0

theorem tailValue64Part0 : tail0 V64 = (-37803170616703041945753600) := by
  decide +kernel

theorem tailValue64Part1 : tail1 V64 = (-15976454781136358363385600) := by
  decide +kernel

theorem tailValue64Part2 : tail2 V64 = (54445815091716517625342400) := by
  decide +kernel

theorem tailValue64Part3 : tail3 V64 = (20849730006791362840118400) := by
  decide +kernel

theorem tailValue64Part4 : tail4 V64 = (0) := by
  decide +kernel

theorem tailValue64 : tail V64 = (21515919700668480156321600) := by
  unfold tail
  rw [tailValue64Part0, tailValue64Part1, tailValue64Part2, tailValue64Part3, tailValue64Part4]
  decide +kernel

end Erdos23Certificate87To88Core
