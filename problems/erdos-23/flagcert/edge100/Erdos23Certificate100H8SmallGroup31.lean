import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup31
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xec [
    (25729678934947288898150400, PairScoredRow.ofMoment 0xec [(0x1, -33356), (0x2, 11), (0x3, -22802), (0x4, -20626), (0x5, -36914), (0x8, 33363), (0xa, 22821), (0x10, 20609), (0x14, -12), (0x18, 36906), (0x21, -4658), (0x22, 1), (0x23, -20685), (0x24, -2880), (0x25, -33486), (0x28, 4659), (0x2a, 20702), (0x30, 2878), (0x34, -11), (0x38, 33480)]),
    (7046083423209614724864000, PairScoredRow.ofMoment 0xec [(0x1, 15360), (0x2, 6053), (0x3, -9499), (0x4, -30905), (0x5, 6896), (0x8, -25153), (0xa, 8473), (0x10, 34646), (0x14, -1659), (0x18, -4211), (0x21, 9507), (0x22, 3746), (0x23, 46598), (0x24, -19129), (0x25, -33830), (0x28, -15569), (0x2a, -41567), (0x30, 21445), (0x34, 8141), (0x38, 20658)])
  ]

end Erdos23Certificate100H8SmallGroup31
