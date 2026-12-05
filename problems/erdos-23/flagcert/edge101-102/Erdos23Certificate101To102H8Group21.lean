import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group21
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x455 [
    (20388754007684647200000000000000, PairScoredRow.ofCut 0x455 0x3 0x1115111111113110 0x0)
  ]

end Erdos23Certificate101To102H8Group21
