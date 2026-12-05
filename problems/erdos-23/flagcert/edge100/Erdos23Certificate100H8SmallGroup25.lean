import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup25
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x1e [
    (29838398793353949839040000000000000, PairScoredRow.ofUpper 0x1e),
    (12334035944299942192320000, PairScoredRow.ofMoment 0x1e [(0x1, -33067), (0x2, 33067), (0x4, 6232), (0x8, -6232), (0x11, -39678), (0x12, 39678), (0x14, 7478), (0x18, -7478), (0x21, -39678), (0x22, 39678), (0x24, 7478), (0x28, -7478), (0x31, -24216), (0x32, 24216), (0x34, 4564), (0x38, -4564)])
  ]

end Erdos23Certificate100H8SmallGroup25
