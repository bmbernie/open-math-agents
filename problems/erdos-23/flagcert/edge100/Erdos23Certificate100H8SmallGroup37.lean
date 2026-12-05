import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup37
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x49e [
    (3347054516564904410496000, PairScoredRow.ofMoment 0x49e [(0x0, -12151), (0x1, -28126), (0x2, -28126), (0x3, -48403), (0x4, 5865), (0x8, 5865), (0xc, -6504), (0x10, 11253), (0x11, -1468), (0x14, 12174), (0x18, 12174), (0x1c, 30601), (0x20, 11253), (0x22, -1468), (0x24, 12174), (0x28, 12174), (0x2c, 30601), (0x30, 27583), (0x34, 11893), (0x38, 11893), (0x3c, 45270)]),
    (5004638327671466254848000, PairScoredRow.ofMoment 0x49e [(0x0, -19111), (0x1, -25171), (0x2, -25171), (0x3, -34497), (0x4, -14846), (0x8, -14846), (0xc, 3365), (0x10, -3194), (0x11, 1353), (0x14, 11206), (0x18, 11206), (0x1c, 15583), (0x20, -3194), (0x22, 1353), (0x24, 11206), (0x28, 11206), (0x2c, 15583), (0x30, 23960), (0x34, 43801), (0x38, 43801), (0x3c, 36088)])
  ]

end Erdos23Certificate100H8SmallGroup37
