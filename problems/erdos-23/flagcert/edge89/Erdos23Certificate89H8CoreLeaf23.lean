import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData23 : List (Nat × (OutsideKey → Int)) := [
  (2228312203224030000000000000, cutPair 25 (matrix 6 0x1) 0x0 0x7777777677767660 0x0),
  (1001808079292790000000000000, edgePair 25 (matrix 6 0x1) 1 178)
]

def g23 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1) pairData23

end Erdos23Certificate89H8Core
