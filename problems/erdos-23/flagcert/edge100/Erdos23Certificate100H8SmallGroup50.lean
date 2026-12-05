import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup50
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xd78 [
    (11279878853905938253824000, PairScoredRow.ofMoment 0xd78 [(0x1, -13381), (0x2, -11597), (0x3, -31369), (0x4, -11597), (0x5, -31369), (0x6, -32043), (0x7, -39462), (0x8, 13381), (0x10, 11597), (0x18, 31369), (0x20, 11597), (0x28, 31369), (0x30, 32043), (0x38, 39462)])
  ]

end Erdos23Certificate100H8SmallGroup50
