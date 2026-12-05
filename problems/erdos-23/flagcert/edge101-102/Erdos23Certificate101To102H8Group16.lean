import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group16
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x44b [
    (538074084764528928000000000000, PairScoredRow.ofCut 0x44b 0x1 0x5555555455545440 0x0)
  ]

end Erdos23Certificate101To102H8Group16
