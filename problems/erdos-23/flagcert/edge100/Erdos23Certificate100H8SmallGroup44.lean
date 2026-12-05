import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup44
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xcde [
    (785893163589256970016000, PairScoredRow.ofMoment 0xcde [(0x0, -21461), (0x1, -11996), (0x2, -11996), (0x3, 741), (0x4, -25535), (0x8, -25535), (0xc, 11634), (0x10, -25535), (0x14, 11634), (0x18, 11634), (0x1c, 38061), (0x20, -25535), (0x24, 11634), (0x28, 11634), (0x2c, 38061), (0x30, 11634), (0x34, 38061), (0x38, 38061), (0x3c, 6014)])
  ]

end Erdos23Certificate100H8SmallGroup44
