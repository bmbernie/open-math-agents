import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData50 : List (Nat × (OutsideKey → Int)) := [
  (2278142754620040000000000000, cutPair 25 (matrix 6 0x45e) 0x23 0x1000000011151115 0x0)
]

def g50 (A : Matrix 8) : Int := pairScore A (matrix 6 0x45e) pairData50

end Erdos23Certificate89H8Core
