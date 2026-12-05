import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup33
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x454 [
    (25986573397123403137920000000000000, PairScoredRow.ofLower 0x454),
    (14445472410414378127872000, PairScoredRow.ofMoment 0x454 [(0x1, 13555), (0x2, -13555), (0x4, -5000), (0x5, 19941), (0x8, -5000), (0x9, 19941), (0xc, 5408), (0xd, 50152), (0x10, 5000), (0x12, -19941), (0x1c, -26706), (0x20, 5000), (0x22, -19941), (0x2c, -26706), (0x30, -5408), (0x32, -50152), (0x34, 26706), (0x38, 26706)]),
    (15682201335257078692224000, PairScoredRow.ofMoment 0x454 [(0x1, 36989), (0x2, -36989), (0x4, -3153), (0x5, 1122), (0x8, -3153), (0x9, 1122), (0xc, 9999), (0xd, 31956), (0x10, 3153), (0x12, -1122), (0x1c, -35272), (0x20, 3153), (0x22, -1122), (0x2c, -35272), (0x30, -9999), (0x32, -31956), (0x34, 35272), (0x38, 35272)]),
    (11219781142859939850816000, PairScoredRow.ofMoment 0x454 [(0x0, 20758), (0x1, 11253), (0x2, 11253), (0x3, 49776), (0x4, -2037), (0x5, 12910), (0x8, -2037), (0x9, 12910), (0xc, -9780), (0xd, -38401), (0x10, -2037), (0x12, 12910), (0x14, -12271), (0x18, -12271), (0x1c, -23947), (0x20, -2037), (0x22, 12910), (0x24, -12271), (0x28, -12271), (0x2c, -23947), (0x30, -9780), (0x32, -38401), (0x34, -23947), (0x38, -23947), (0x3c, 10875)])
  ]

end Erdos23Certificate100H8SmallGroup33
