import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup35
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x456 [
    (3560195389727386206720000000000000, PairScoredRow.ofLower 0x456),
    (10776058609911715524096000, PairScoredRow.ofMoment 0x456 [(0x10, 38213), (0x12, 28510), (0x14, 20906), (0x18, 19288), (0x1c, 43793), (0x20, -38213), (0x22, -28510), (0x24, -20906), (0x28, -19288), (0x2c, -43793)]),
    (12635630560272101614848000, PairScoredRow.ofMoment 0x456 [(0x0, -29728), (0x1, -31477), (0x2, -16540), (0x3, -561), (0x4, -18394), (0x8, 18930), (0x9, 18130), (0xc, -12264), (0x10, -8159), (0x12, 18724), (0x14, -32919), (0x18, 8279), (0x1c, -3801), (0x20, -8159), (0x22, 18724), (0x24, -32919), (0x28, 8279), (0x2c, -3801), (0x30, -4631), (0x32, 2538), (0x34, -15944), (0x38, 13551), (0x3c, 55158)]),
    (17954775247113670775040000, PairScoredRow.ofMoment 0x456 [(0x0, -13242), (0x1, -15128), (0x2, -10170), (0x3, -12410), (0x4, 6958), (0x8, 16403), (0x9, 15734), (0xc, 18891), (0x10, 5017), (0x12, 20317), (0x14, -25594), (0x18, 143), (0x1c, -20862), (0x20, 5017), (0x22, 20317), (0x24, -25594), (0x28, 143), (0x2c, -20862), (0x30, -13442), (0x32, -40995), (0x34, 9940), (0x38, 9715), (0x3c, 57494)])
  ]

end Erdos23Certificate100H8SmallGroup35
