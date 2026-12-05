import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup49
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xd70 [
    (12522477581440408036224000, PairScoredRow.ofMoment 0xd70 [(0x1, 1183), (0x2, 22206), (0x3, 30889), (0x4, -23389), (0x5, -29327), (0x6, -1562), (0x8, 1183), (0x9, 2399), (0x10, 22206), (0x12, 45034), (0x18, 30889), (0x20, -23389), (0x24, -47432), (0x28, -29327), (0x30, -1562)]),
    (6065699861682893101824000, PairScoredRow.ofMoment 0xd70 [(0x0, 67936), (0x1, 21975), (0x2, 21975), (0x3, 2433), (0x4, 21975), (0x5, 2433), (0x6, 2433), (0x7, -34612), (0x8, 21975), (0x9, -4310), (0x10, 21975), (0x12, -4310), (0x18, 2433), (0x20, 21975), (0x24, -4310), (0x28, 2433), (0x30, 2433), (0x38, -34612)]),
    (44401459308363971928576000, PairScoredRow.ofMoment 0xd70 [(0x1, -20302), (0x2, -20302), (0x3, -25719), (0x4, -20302), (0x5, -25719), (0x6, -25719), (0x7, -42179), (0x8, 20302), (0x10, 20302), (0x18, 25719), (0x20, 20302), (0x28, 25719), (0x30, 25719), (0x38, 42179)])
  ]

end Erdos23Certificate100H8SmallGroup49
