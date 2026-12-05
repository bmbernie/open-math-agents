import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group15
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x1df8 [
    (2859169021956878400000000000000, PairScoredRow.ofUpper 0x1df8),
    (2831766091001860320000000000000, PairScoredRow.ofCut 0x1df8 0x38 0xfe 0x1),
    (77757666702408000000, PairScoredRow.ofMoment 0x1df8 [(0x1, -26057), (0x2, -26057), (0x3, 27179), (0x4, -26057), (0x5, 27179), (0x6, 27179), (0x7, -27331), (0x8, 26057), (0x10, 26057), (0x18, -27179), (0x20, 26057), (0x28, -27179), (0x30, -27179), (0x38, 27331)])
  ]

end Erdos23Certificate101To102H8Group15
