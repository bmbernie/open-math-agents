import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group17
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4a3 [
    (29652335442189250560000000000000, PairScoredRow.ofCut 0x4a3 0x1 0x111055403110540 0x0),
    (13606521259303969920000000000000, PairScoredRow.ofCut 0x4a3 0x34 0x40402000746 0x0),
    (157540163107928832000, PairScoredRow.ofMoment 0x4a3 [(0x0, -563), (0x1, 828), (0x2, 9024), (0x4, 9024), (0x6, 35309), (0x8, -17140), (0x9, -5337), (0xa, -18146), (0x10, -17140), (0x11, -5337), (0x14, -18146), (0x18, -30146), (0x19, -30584), (0x20, 14715), (0x22, 41974), (0x24, 41974), (0x26, 11234), (0x28, -14047), (0x2a, 15818), (0x30, -14047), (0x34, 15818), (0x38, -26090)])
  ]

end Erdos23Certificate101To102H8Group17
