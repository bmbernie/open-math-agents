import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup34
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x455 [
    (25067126206989719788320000000000000, PairScoredRow.ofCut 0x455 0x3 0x1115111111113110 0x0)
  ]

end Erdos23Certificate100H8SmallGroup34
