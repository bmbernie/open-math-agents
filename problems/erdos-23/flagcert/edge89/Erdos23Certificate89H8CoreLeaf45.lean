import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData45 : List (Nat × (OutsideKey → Int)) := [
  (660331233223200000000000000, cutPair 25 (matrix 6 0x4d) 0x1 0x1515153515141414 0x0),
  (939137753917440000000000000, cutPair 25 (matrix 6 0x4d) 0x1c 0x404042700040426 0x0),
  (1269303370529040000000000000, cutPair 25 (matrix 6 0x4d) 0x12 0x1500153211001522 0x0),
  (286143534396720000000000000, cutPair 25 (matrix 6 0x4d) 0x3e 0x1010301010103 0x0),
  (8166096250860240000000000000, edgePair 25 (matrix 6 0x4d) 1 178),
  (150408780900840000000000000, cutPair 25 (matrix 6 0x4d) 0x25 0x400000015151505 0x0)
]

def g45 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4d) pairData45

end Erdos23Certificate89H8Core
