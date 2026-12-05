import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData47 : List (Nat × (OutsideKey → Int)) := [
  (791786062059300000000000000, cutPair 25 (matrix 6 0xcde) 0x3 0x1111111111111010 0x0),
  (173031239816820000000000000, edgePair 25 (matrix 6 0xcde) (-1) (-178))
]

def g47 (A : Matrix 8) : Int := pairScore A (matrix 6 0xcde) pairData47

end Erdos23Certificate89H8Core
