import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group12
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xec [
    (5409926509885261056000000000000, PairScoredRow.ofLower 0xec),
    (868413292816927334400, PairScoredRow.ofMoment 0xec [(0x1, 31643), (0x2, 9165), (0x3, 32260), (0x4, 10392), (0x5, 33230), (0x8, -25979), (0xa, -13292), (0x10, -25221), (0x14, -11723), (0x18, -40475), (0x21, 14765), (0x22, 4277), (0x23, 26921), (0x24, 4849), (0x25, 27730), (0x28, -12122), (0x2a, -11092), (0x30, -11769), (0x34, -9783), (0x38, -33776)])
  ]

end Erdos23Certificate101To102H8Group12
