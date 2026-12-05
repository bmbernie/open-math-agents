import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group38
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x456 [
    (10861690110851010816000, PairScoredRow.ofMoment 0x456 [(0x10, -37708), (0x12, -32439), (0x14, -20960), (0x18, -17259), (0x1c, -42292), (0x20, 37708), (0x22, 32439), (0x24, 20960), (0x28, 17259), (0x2c, 42292)]),
    (6252690910046853888000, PairScoredRow.ofMoment 0x456 [(0x0, -8740), (0x1, 35830), (0x2, -7568), (0x3, -4560), (0x4, 4995), (0x8, -11879), (0x9, 4411), (0xc, -2128), (0x10, -7269), (0x12, -37783), (0x14, 31479), (0x18, -13034), (0x1c, 31714), (0x20, -7269), (0x22, -37783), (0x24, 31479), (0x28, -13034), (0x2c, 31714), (0x30, -14912), (0x32, 10636), (0x34, 9378), (0x38, -13450), (0x3c, -21756)])
  ]

end Erdos23Certificate101To102H8Group38
