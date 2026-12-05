import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group6
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4d [
    (22615024075428153600000000000000, PairScoredRow.ofLower 0x4d),
    (26778867395749983360000000000000, PairScoredRow.ofCut 0x4d 0x1 0x1515153515141410 0x0),
    (4410895245711736320000000000000, PairScoredRow.ofCut 0x4d 0x1c 0x404043700040406 0x0)
  ]

end Erdos23Certificate101To102H8Group6
