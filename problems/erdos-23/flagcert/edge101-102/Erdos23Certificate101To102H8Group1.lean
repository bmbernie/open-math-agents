import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group1
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x0 [
    (40106725613738784000000000000, PairScoredRow.ofLower 0x0),
    (317194591609360080000000000000, PairScoredRow.ofCut 0x0 0x3f 0x1100111177 0x0)
  ]

end Erdos23Certificate101To102H8Group1
