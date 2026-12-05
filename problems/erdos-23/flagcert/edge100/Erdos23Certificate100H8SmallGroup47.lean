import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup47
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xce6 [
    (18749578158916158597120000000000000, PairScoredRow.ofLower 0xce6),
    (34422275287687770983808000, PairScoredRow.ofMoment 0xce6 [(0x1, 49895), (0x2, -49895), (0x9, 50105), (0xa, -50105)])
  ]

end Erdos23Certificate100H8SmallGroup47
