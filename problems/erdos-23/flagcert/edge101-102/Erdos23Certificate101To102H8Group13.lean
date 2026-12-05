import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group13
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4ad [
    (11884318706948244480000000000000, PairScoredRow.ofLower 0x4ad),
    (17333665524054190080000000000000, PairScoredRow.ofCut 0x4ad 0x3 0x111051101310110 0x0),
    (18161221973584314240000000000000, PairScoredRow.ofCut 0x4ad 0x2a 0x10000001330033 0x0),
    (2214604346031044352000, PairScoredRow.ofMoment 0x4ad [(0x1, -20810), (0x2, 20810), (0x4, -21976), (0x5, -34579), (0x8, 21976), (0xa, 34579), (0x10, 1863), (0x11, -13706), (0x14, -14316), (0x15, -42887), (0x18, 22572), (0x20, -1863), (0x22, 13706), (0x24, -22572), (0x28, 14316), (0x2a, 42887), (0x34, -11971), (0x38, 11971)])
  ]

end Erdos23Certificate101To102H8Group13
