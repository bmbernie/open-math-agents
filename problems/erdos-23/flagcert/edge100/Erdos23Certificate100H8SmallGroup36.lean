import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup36
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x45e [
    (4773641194497801669120000000000000, PairScoredRow.ofLower 0x45e)
  ]

end Erdos23Certificate100H8SmallGroup36
