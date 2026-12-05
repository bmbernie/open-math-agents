import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group22
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0xd78 [
    (9208304373270119040000000000000, PairScoredRow.ofCut 0xd78 0x9 0x1010011000500d4 0x0),
    (292669371116115840000, PairScoredRow.ofMoment 0xd78 [(0x0, -32956), (0x1, 5291), (0x2, -7013), (0x3, -24544), (0x4, -7013), (0x5, -24544), (0x6, -31562), (0x7, 44191), (0x8, 5291), (0x10, -7013), (0x12, 13294), (0x18, -24544), (0x20, -7013), (0x24, 13294), (0x28, -24544), (0x30, -31562), (0x38, 44191)]),
    (6896768914108047744000, PairScoredRow.ofMoment 0xd78 [(0x1, -16926), (0x2, 27794), (0x3, 2415), (0x4, 27794), (0x5, 2415), (0x6, 45303), (0x7, 33234), (0x8, 16926), (0x10, -27794), (0x18, -2415), (0x20, -27794), (0x28, -2415), (0x30, -45303), (0x38, -33234)]),
    (4367572086202706304000, PairScoredRow.ofMoment 0xd78 [(0x1, -38443), (0x2, 8041), (0x3, -32852), (0x4, 8041), (0x5, -32852), (0x6, 4805), (0x7, -34804), (0x8, 38443), (0x10, -8041), (0x18, 32852), (0x20, -8041), (0x28, 32852), (0x30, -4805), (0x38, 34804)])
  ]

end Erdos23Certificate101To102H8Group22
