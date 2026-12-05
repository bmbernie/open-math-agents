import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group26
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x3 [
    (2235842424954008640000000000000, PairScoredRow.ofCut 0x3 0x39 0x40405440545455 0x0),
    (2532316474643820480000000000000, PairScoredRow.ofCut 0x3 0x3e 0x2020202020203 0x0),
    (197796968477361792000, PairScoredRow.ofMoment 0x3 [(0x0, -4284), (0x1, -14829), (0x2, -16619), (0x4, -16619), (0x6, 17253), (0x8, 16266), (0x9, 14640), (0xa, -2813), (0xc, -2813), (0xe, -5610), (0x10, 16266), (0x11, 14640), (0x12, -2813), (0x14, -2813), (0x16, -5610), (0x18, -2683), (0x19, 1643), (0x1a, 16291), (0x1c, 16291), (0x1e, -33659), (0x20, 16266), (0x21, 14640), (0x22, -2813), (0x24, -2813), (0x26, -5610), (0x28, -2683), (0x29, 1643), (0x2a, 16291), (0x2c, 16291), (0x2e, -33659), (0x30, -2683), (0x31, 1643), (0x32, 16291), (0x34, 16291), (0x36, -33659), (0x38, 6248), (0x39, 3538), (0x3a, 33418), (0x3c, 33418), (0x3e, 5199)])
  ]

end Erdos23Certificate101To102H8Group26
