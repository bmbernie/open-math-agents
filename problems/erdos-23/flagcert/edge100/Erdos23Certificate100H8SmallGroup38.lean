import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup38
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4a0 [
    (1954394391583331492256000, PairScoredRow.ofMoment 0x4a0 [(0x0, -54140), (0x1, 1970), (0x2, 1970), (0x3, -13488), (0x4, 1970), (0x5, -13488), (0x6, -13488), (0x7, 24654), (0x8, 1970), (0x9, -13488), (0xa, -13488), (0xb, 24654), (0x10, 1970), (0x11, -13488), (0x14, -13488), (0x15, 24654), (0x18, -13488), (0x19, 24654), (0x20, 1970), (0x22, -13488), (0x24, -13488), (0x26, 24654), (0x28, -13488), (0x2a, 24654), (0x30, -13488), (0x34, 24654), (0x38, 24654)]),
    (4805000835175835477568000, PairScoredRow.ofMoment 0x4a0 [(0x7, -35355), (0xb, 35355), (0x15, 35355), (0x19, -35355), (0x26, 35355), (0x2a, -35355), (0x34, -35355), (0x38, 35355)]),
    (13546321793178243521760000, PairScoredRow.ofMoment 0x4a0 [(0x3, 31542), (0x5, -8255), (0x6, -33621), (0x7, 2732), (0x9, 8255), (0xa, 33621), (0xb, -19408), (0x11, -31542), (0x14, 33621), (0x15, 1633), (0x18, -33621), (0x19, 15044), (0x22, -31542), (0x24, 8255), (0x26, 15044), (0x28, -8255), (0x2a, 1633), (0x30, 31542), (0x34, -19408), (0x38, 2732)])
  ]

end Erdos23Certificate100H8SmallGroup38
