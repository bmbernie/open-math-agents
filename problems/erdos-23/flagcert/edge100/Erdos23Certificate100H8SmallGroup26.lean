import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup26
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4b [
    (5055187855025479469760000000000000, PairScoredRow.ofUpper 0x4b),
    (3670077640186087986240000, PairScoredRow.ofMoment 0x4b [(0x0, 18007), (0x1, -26448), (0x2, 17203), (0x4, 17203), (0x6, -1633), (0x8, 17203), (0xa, -1633), (0xc, -1633), (0xe, -16302), (0x10, 17203), (0x12, -1633), (0x14, -1633), (0x16, -16302), (0x18, -1633), (0x1a, -16302), (0x1c, -16302), (0x1e, 3646), (0x20, 65059), (0x21, -16822), (0x22, 20587), (0x24, 20587), (0x26, 2516), (0x28, 20587), (0x2a, 2516), (0x2c, 2516), (0x2e, -8618), (0x30, 20587), (0x32, 2516), (0x34, 2516), (0x36, -8618), (0x38, 2516), (0x3a, -8618), (0x3c, -8618), (0x3e, 12413)])
  ]

end Erdos23Certificate100H8SmallGroup26
