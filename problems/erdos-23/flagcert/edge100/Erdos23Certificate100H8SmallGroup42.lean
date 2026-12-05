import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup42
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4ad [
    (93453884916300495417600000000000000, PairScoredRow.ofUpper 0x4ad)
  ]

end Erdos23Certificate100H8SmallGroup42
