import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group30
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xce6 [
    (26518432757366753280000000000000, PairScoredRow.ofCut 0xce6 0x34 0x10001000f0f 0x0)
  ]

end Erdos23Certificate101To102H8Group30
