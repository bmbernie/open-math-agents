import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup20
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x1 [
    (3560360796152871457824000, PairScoredRow.ofMoment 0x1 [(0x0, 18714), (0x1, -6355), (0x2, -6355), (0x4, 488), (0x5, -14508), (0x6, -14508), (0x8, 488), (0x9, -14508), (0xa, -14508), (0xc, 8673), (0xd, 9366), (0xe, 9366), (0x10, 488), (0x11, -14508), (0x12, -14508), (0x14, 8673), (0x15, 9366), (0x16, 9366), (0x18, 8673), (0x19, 9366), (0x1a, 9366), (0x1c, 30685), (0x1d, 9681), (0x1e, 9681), (0x20, 488), (0x21, -14508), (0x22, -14508), (0x24, 8673), (0x25, 9366), (0x26, 9366), (0x28, 8673), (0x29, 9366), (0x2a, 9366), (0x2c, 30685), (0x2d, 9681), (0x2e, 9681), (0x30, 8673), (0x31, 9366), (0x32, 9366), (0x34, 30685), (0x35, 9681), (0x36, 9681), (0x38, 30685), (0x39, 9681), (0x3a, 9681), (0x3c, -21010), (0x3d, -26669), (0x3e, -26669)])
  ]

end Erdos23Certificate100H8SmallGroup20
