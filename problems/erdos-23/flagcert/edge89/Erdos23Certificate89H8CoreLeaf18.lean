import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData18 : List (Nat × (OutsideKey → Int)) := [
  (222861791212830000000000000, cutPair 25 (matrix 6 0x455) 0x3c 0x400040227 0x0),
  (1271137623954660000000000000, cutPair 25 (matrix 6 0x455) 0x3e 0x1000100010223 0x0),
  (7647002531409780000000000000, edgePair 25 (matrix 6 0x455) 1 178)
]

def g18 (A : Matrix 8) : Int := pairScore A (matrix 6 0x455) pairData18

end Erdos23Certificate89H8Core
