import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group27
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x44d [
    (6093927927581155200000000000000, PairScoredRow.ofCut 0x44d 0x5 0x1505050505050504 0x0)
  ]

end Erdos23Certificate101To102H8Group27
