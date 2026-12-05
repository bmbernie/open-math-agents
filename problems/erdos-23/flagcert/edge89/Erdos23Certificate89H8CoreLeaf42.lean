import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData42 : List (Nat × (OutsideKey → Int)) := [
  (326497109760360000000000000, cutPair 25 (matrix 6 0x4a3) 0x39 0x4000110555 0x0),
  (942806260768680000000000000, cutPair 25 (matrix 6 0x4a3) 0xb 0x111011101110111 0x0),
  (3015512631719280000000000000, edgePair 25 (matrix 6 0x4a3) 1 178)
]

def g42 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4a3) pairData42

end Erdos23Certificate89H8Core
