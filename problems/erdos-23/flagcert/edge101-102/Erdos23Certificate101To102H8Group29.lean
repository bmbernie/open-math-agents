import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group29
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xde [
    (7748170167682042560000000000000, PairScoredRow.ofCut 0xde 0x23 0x1000000011111111 0x0),
    (1135349065691628480000000000000, PairScoredRow.ofCut 0xde 0x3 0x1111111f11101000 0x0),
    (329384584389522816000, PairScoredRow.ofMoment 0xde [(0x0, -29614), (0x1, -8445), (0x2, -8445), (0x3, -24962), (0x4, 5717), (0x8, 5717), (0xc, 13284), (0x10, 5717), (0x14, 13284), (0x18, 13284), (0x1c, 45213), (0x20, -19568), (0x21, -36150), (0x22, -36150), (0x23, -9459), (0x24, 9718), (0x28, 9718), (0x2c, 9640), (0x30, 9718), (0x34, 9640), (0x38, 9640), (0x3c, 45138)])
  ]

end Erdos23Certificate101To102H8Group29
