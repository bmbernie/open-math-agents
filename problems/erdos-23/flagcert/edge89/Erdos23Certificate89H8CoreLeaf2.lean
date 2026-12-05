import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData2 : List (Nat × (OutsideKey → Int)) := [
  (381504331935342000000000000, cutPair 25 (matrix 6 0x0) 0x3f 0x100010117 0x0)
]

def g2 (A : Matrix 8) : Int := pairScore A (matrix 6 0x0) pairData2

end Erdos23Certificate89H8Core
