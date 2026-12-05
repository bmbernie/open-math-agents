import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup48
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xcec [
    (7794140471602054416000000000000000, PairScoredRow.ofLower 0xcec),
    (7083849097928816535168000, PairScoredRow.ofMoment 0xcec [(0x0, 2309), (0x1, -25277), (0x2, -25277), (0x3, -53053), (0x4, 9964), (0x5, -17579), (0x8, 9964), (0xa, -17579), (0x10, 18270), (0x14, 20107), (0x18, 20107), (0x20, 18270), (0x24, 20107), (0x28, 20107), (0x30, 21789), (0x34, 34102), (0x38, 34102)])
  ]

end Erdos23Certificate100H8SmallGroup48
