import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData19 : List (Nat × (OutsideKey → Int)) := [
  (720494745583536000000000000, cutPair 25 (matrix 6 0xec) 0x2b 0x11001100110015 0x0),
  (645657205818240000000000000, cutPair 25 (matrix 6 0xec) 0x35 0x5040100050d 0x0)
]

def g19 (A : Matrix 8) : Int := pairScore A (matrix 6 0xec) pairData19

end Erdos23Certificate89H8Core
