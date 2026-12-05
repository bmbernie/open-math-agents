import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData13 : List (Nat × (OutsideKey → Int)) := [
  (173642657625360000000000000, cutPair 25 (matrix 6 0x3) 0x2 0x5753535253525212 0x0),
  (2412654672498840000000000000, cutPair 25 (matrix 6 0x3) 0x3f 0x100010117 0x0),
  (615697733199780000000000000, cutPair 25 (matrix 6 0x3) 0x39 0x40405440545455 0x0),
  (264743911097820000000000000, cutPair 25 (matrix 6 0x3) 0x3f 0x1010101010115 0x0),
  (299594726184600000000000000, edgePair 25 (matrix 6 0x3) 1 178)
]

def g13 (A : Matrix 8) : Int := pairScore A (matrix 6 0x3) pairData13

end Erdos23Certificate89H8Core
