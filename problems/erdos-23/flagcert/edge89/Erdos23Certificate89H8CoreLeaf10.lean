import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData10 : List (Nat × (OutsideKey → Int)) := [
  (8740217573079300000000000000, cutPair 25 (matrix 6 0xcec) 0xa 0x11100110011002a 0x0)
]

def g10 (A : Matrix 8) : Int := pairScore A (matrix 6 0xcec) pairData10

end Erdos23Certificate89H8Core
