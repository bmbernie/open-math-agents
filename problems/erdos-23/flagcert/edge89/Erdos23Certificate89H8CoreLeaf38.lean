import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData38 : List (Nat × (OutsideKey → Int)) := [
  (341476846069590000000000000, cutPair 25 (matrix 6 0x1df8) 0x38 0xfe 0x1),
  (56478859110828000, momentPair 25 6 [(0x1, 35639), (0x2, 35639), (0x3, -10360), (0x4, 35639), (0x5, -10360), (0x6, -10360), (0x7, 29456), (0x8, -35639), (0x10, -35639), (0x18, 10360), (0x20, -35639), (0x28, 10360), (0x30, 10360), (0x38, -29456)]),
  (66203507343204000, momentPair 25 6 [(0x1, -38103), (0x2, -38103), (0x3, 14554), (0x4, -38103), (0x5, 14554), (0x6, 14554), (0x7, 2988), (0x8, 38103), (0x10, 38103), (0x18, -14554), (0x20, 38103), (0x28, -14554), (0x30, -14554), (0x38, -2988)]),
  (1334317464170460000000000000, edgePair 25 (matrix 6 0x1df8) (-1) (-178))
]

def g38 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1df8) pairData38

end Erdos23Certificate89H8Core
