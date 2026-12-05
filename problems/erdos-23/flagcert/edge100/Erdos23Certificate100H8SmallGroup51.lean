import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup51
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xdf8 [
    (20251782849987680080320000000000000, PairScoredRow.ofLower 0xdf8),
    (5605854828068305863360000, PairScoredRow.ofMoment 0xdf8 [(0x1, -29382), (0x2, -29382), (0x3, -39290), (0x4, 26400), (0x5, 12699), (0x6, 12699), (0x7, -26648), (0x8, 29382), (0x10, 29382), (0x18, 39290), (0x20, -26400), (0x28, -12699), (0x30, -12699), (0x38, 26648)])
  ]

end Erdos23Certificate100H8SmallGroup51
