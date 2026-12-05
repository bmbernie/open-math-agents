import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup43
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4ec [
    (193233746822291062272000, PairScoredRow.ofMoment 0x4ec [(0x0, 42355), (0x1, 32067), (0x2, 14436), (0x3, 2622), (0x4, 14436), (0x5, 2622), (0x8, 30472), (0xa, 5327), (0x10, 30472), (0x14, 5327), (0x18, 11352), (0x20, 12740), (0x22, -22520), (0x24, -22520), (0x28, -9666), (0x2a, -40358), (0x30, -9666), (0x34, -40358), (0x38, -9139)])
  ]

end Erdos23Certificate100H8SmallGroup43
