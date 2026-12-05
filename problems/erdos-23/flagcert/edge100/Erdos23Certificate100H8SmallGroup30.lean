import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup30
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xde [
    (3797722169144294751360000000000000, PairScoredRow.ofUpper 0xde),
    (31461868825154526084480000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (19649562070244094527616000, PairScoredRow.ofMoment 0xde [(0x4, 33067), (0x8, -37630), (0xc, -4577), (0x10, 4563), (0x14, 37747), (0x18, -33169), (0x24, 32195), (0x28, -36638), (0x2c, -4559), (0x30, 4443), (0x34, 37593), (0x38, -33034)]),
    (3137418450673648694784000, PairScoredRow.ofMoment 0xde [(0x0, -10250), (0x1, -29020), (0x2, -29020), (0x3, -48949), (0x4, 7364), (0x8, 7364), (0xc, 4584), (0x10, 7364), (0x14, 4584), (0x18, 4584), (0x1c, 43689), (0x20, 10145), (0x21, 3351), (0x22, 3351), (0x23, -4471), (0x24, 25365), (0x28, 25365), (0x2c, 15907), (0x30, 25365), (0x34, 15907), (0x38, 15907), (0x3c, 29078)]),
    (973380407035820015232000, PairScoredRow.ofMoment 0xde [(0x1, -52118), (0x2, 52118), (0x21, -47788), (0x22, 47788)]),
    (4624983833316680655360000, PairScoredRow.ofMoment 0xde [(0x0, 16764), (0x1, 10657), (0x2, 10657), (0x3, 33394), (0x4, 1363), (0x8, 1363), (0xc, 28384), (0x10, 1363), (0x14, 28384), (0x18, 28384), (0x1c, -3900), (0x20, -12443), (0x21, -2908), (0x22, -2908), (0x23, -33655), (0x24, -36524), (0x28, -36524), (0x2c, -443), (0x30, -36524), (0x34, -443), (0x38, -443), (0x3c, -25137)])
  ]

end Erdos23Certificate100H8SmallGroup30
