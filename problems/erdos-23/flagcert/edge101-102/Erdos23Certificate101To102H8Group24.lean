import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group24
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xd70 [
    (88219428953572224000, PairScoredRow.ofMoment 0xd70 [(0x1, -29321), (0x2, -29321), (0x3, -11195), (0x4, -29321), (0x5, -11195), (0x6, -11195), (0x7, -45220), (0x8, 29321), (0x10, 29321), (0x18, 11195), (0x20, 29321), (0x28, 11195), (0x30, 11195), (0x38, 45220)]),
    (137372353275193344000, PairScoredRow.ofMoment 0xd70 [(0x1, -32278), (0x2, -32278), (0x3, 21655), (0x4, -32278), (0x5, 21655), (0x6, 21655), (0x7, -21624), (0x8, 32278), (0x10, 32278), (0x18, -21655), (0x20, 32278), (0x28, -21655), (0x30, -21655), (0x38, 21624)]),
    (3420232214887724544000, PairScoredRow.ofMoment 0xd70 [(0x1, -24298), (0x2, -24298), (0x3, -16330), (0x4, -24298), (0x5, -16330), (0x6, -16330), (0x7, -49283), (0x8, 24298), (0x10, 24298), (0x18, 16330), (0x20, 24298), (0x28, 16330), (0x30, 16330), (0x38, 49283)])
  ]

end Erdos23Certificate101To102H8Group24
