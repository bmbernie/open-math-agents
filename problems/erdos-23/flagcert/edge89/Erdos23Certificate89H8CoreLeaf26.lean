import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData26 : List (Nat × (OutsideKey → Int)) := [
  (156522958986240000000000000, cutPair 25 (matrix 6 0x4de) 0x1c 0x11111150000000d 0x0),
  (210327726137760000000000000, cutPair 25 (matrix 6 0x4de) 0x1c 0x101150000000e 0x0),
  (535602000281040000000000000, cutPair 25 (matrix 6 0x4de) 0x23 0x1000000011111115 0x0)
]

def g26 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4de) pairData26

end Erdos23Certificate89H8Core
