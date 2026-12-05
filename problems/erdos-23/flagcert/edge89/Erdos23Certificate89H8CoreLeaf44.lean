import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData44 : List (Nat × (OutsideKey → Int)) := [
  (106386698685960000000000000, cutPair 25 (matrix 6 0x5e) 0x23 0x1110100011151110 0x0),
  (3275976618157320000000000000, cutPair 25 (matrix 6 0x5e) 0x33 0x111110001115 0x0),
  (1280308891082760000000000000, cutPair 25 (matrix 6 0x5e) 0x1c 0x115111f0000000a 0x0),
  (9266648306232240000000000000, edgePair 25 (matrix 6 0x5e) 1 178)
]

def g44 (A : Matrix 8) : Int := pairScore A (matrix 6 0x5e) pairData44

end Erdos23Certificate89H8Core
