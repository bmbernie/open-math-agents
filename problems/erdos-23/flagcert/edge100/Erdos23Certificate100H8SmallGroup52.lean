import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup52
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x1df8 [
    (765285620174409882240000, PairScoredRow.ofMoment 0x1df8 [(0x1, 25946), (0x2, 25946), (0x3, -15607), (0x4, 25946), (0x5, -15607), (0x6, -15607), (0x7, 47432), (0x8, -25946), (0x10, -25946), (0x18, 15607), (0x20, -25946), (0x28, 15607), (0x30, 15607), (0x38, -47432)])
  ]

end Erdos23Certificate100H8SmallGroup52
