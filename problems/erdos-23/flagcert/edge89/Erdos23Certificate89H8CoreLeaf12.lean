import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData12 : List (Nat × (OutsideKey → Int)) := [
  (1183173739868736000, momentPair 25 6 [(0x1, -11926), (0x2, 12946), (0x3, 40376), (0x4, 12946), (0x5, 40376), (0x6, 35525), (0x7, -292), (0x8, 11926), (0x10, -12946), (0x18, -40376), (0x20, -12946), (0x28, -40376), (0x30, -35525), (0x38, 292)]),
  (1735203740636520000000000000, cutPair 25 (matrix 6 0xd78) 0x36 0x1010000010f 0x0),
  (11537454047149800000000000000, edgePair 25 (matrix 6 0xd78) 1 178)
]

def g12 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd78) pairData12

end Erdos23Certificate89H8Core
