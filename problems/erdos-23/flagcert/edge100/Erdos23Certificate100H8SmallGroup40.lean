import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup40
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4a3 [
    (20438446603657680702720000000000000, PairScoredRow.ofUpper 0x4a3),
    (88489810646875983856896000, PairScoredRow.ofMoment 0x4a3 [(0x2, 21967), (0x4, -21967), (0x8, 17100), (0x9, 15646), (0xa, 38993), (0x10, -17100), (0x11, -15646), (0x14, -38993), (0x22, 25728), (0x24, -25728), (0x28, 22778), (0x2a, 35764), (0x30, -22778), (0x34, -35764)]),
    (13919053454465110592256000, PairScoredRow.ofMoment 0x4a3 [(0x2, 24552), (0x4, -24552), (0x8, 26705), (0x9, 26516), (0xa, 33801), (0x10, -26705), (0x11, -26516), (0x14, -33801), (0x22, 3831), (0x24, -3831), (0x28, 9409), (0x2a, 41656), (0x30, -9409), (0x34, -41656)])
  ]

end Erdos23Certificate100H8SmallGroup40
