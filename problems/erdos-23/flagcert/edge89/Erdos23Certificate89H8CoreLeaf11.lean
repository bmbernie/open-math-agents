import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData11 : List (Nat × (OutsideKey → Int)) := [
  (114626104101432000, momentPair 25 6 [(0x13, -35355), (0x15, 35355), (0x1a, 35355), (0x1c, -35355), (0x23, 35355), (0x25, -35355), (0x2a, -35355), (0x2c, 35355)]),
  (15134877226854000, momentPair 25 6 [(0x0, -70227), (0x1, 16120), (0x2, 16120), (0x3, 15620), (0x4, 16120), (0x5, 15620), (0x8, 16120), (0xa, 15620), (0xc, 15620), (0x10, 3967), (0x11, -1412), (0x12, -1412), (0x13, 15224), (0x14, -1412), (0x15, 15224), (0x18, -1412), (0x1a, 15224), (0x1c, 15224), (0x20, 3967), (0x21, -1412), (0x22, -1412), (0x23, 15224), (0x24, -1412), (0x25, 15224), (0x28, -1412), (0x2a, 15224), (0x2c, 15224), (0x30, 12627), (0x31, -7778), (0x32, -7778), (0x33, 13692), (0x34, -7778), (0x35, 13692), (0x38, -7778), (0x3a, 13692), (0x3c, 13692)]),
  (2824750275454800000000000000, cutPair 25 (matrix 6 0xc) 0x0 0x153f153e153e1428 0x0),
  (451684906058925000000000000, cutPair 25 (matrix 6 0xc) 0x3 0x1537153115311110 0x0),
  (1271137623954660000000000000, edgePair 25 (matrix 6 0xc) 1 178)
]

def g11 (A : Matrix 8) : Int := pairScore A (matrix 6 0xc) pairData11

end Erdos23Certificate89H8Core
