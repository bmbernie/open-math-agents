import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup46
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xce2 [
    (9448619478855897795840000, PairScoredRow.ofMoment 0xce2 [(0x0, 17036), (0x1, 8069), (0x2, -19563), (0x3, -9900), (0x4, 31718), (0x6, 3845), (0x8, -19134), (0x9, -18594), (0xa, -28530), (0xb, -47248), (0x10, 11756), (0x14, 37542), (0x18, -20333), (0x20, 11756), (0x24, 37542), (0x28, -20333), (0x30, 12604), (0x34, 17088), (0x38, -3444)])
  ]

end Erdos23Certificate100H8SmallGroup46
