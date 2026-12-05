import FlagReplayCore

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def pairData27 : List (Nat × (OutsideKey → Int)) := [
  (2157082028529120000000000000, cutPair 25 (matrix 6 0x4ac) 0x3 0x111051101310110 0x0),
  (398202699909168000, momentPair 25 6 [(0x0, 37853), (0x1, -30276), (0x2, -30276), (0x3, -33024), (0x4, 27842), (0x5, -16071), (0x8, 27842), (0xa, -16071), (0x10, 5739), (0x11, -24621), (0x14, -8151), (0x15, -17711), (0x18, 25667), (0x20, 5739), (0x22, -24621), (0x24, 25667), (0x28, -8151), (0x2a, -17711), (0x30, -7766), (0x34, 8943), (0x38, 8943)]),
  (2164419042231600000000000000, cutPair 25 (matrix 6 0x4ac) 0x3 0x110051001300530 0x0),
  (851093589487680000000000000, cutPair 25 (matrix 6 0x4ac) 0x3 0x111051001310510 0x0),
  (282475027545480000000000000, cutPair 25 (matrix 6 0x4ac) 0x27 0x101010101030103 0x0),
  (6280483729322880000000000000, edgePair 25 (matrix 6 0x4ac) (-1) (-178))
]

def g27 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ac) pairData27

end Erdos23Certificate89H8Core
