import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group2
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x1 [
    (1838640959814083040000000000000, PairScoredRow.ofLower 0x1),
    (2688832096616358000000000000000, PairScoredRow.ofCut 0x1 0x0 0x7777777677767660 0x0),
    (857931686258391360000000000000, PairScoredRow.ofCut 0x1 0x3e 0x202022222232323 0x0)
  ]

end Erdos23Certificate101To102H8Group2
