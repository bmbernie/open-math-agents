import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate101To102H8Group42
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 101 102 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x49e [
    (3888536876285048064000, PairScoredRow.ofMoment 0x49e [(0x0, 20857), (0x1, 23756), (0x2, 23756), (0x3, 31778), (0x4, 1948), (0x8, 1948), (0xc, -8598), (0x10, 15647), (0x11, 8813), (0x14, -13251), (0x18, -13251), (0x1c, -38213), (0x20, 15647), (0x22, 8813), (0x24, -13251), (0x28, -13251), (0x2c, -38213), (0x30, -17524), (0x34, -22589), (0x38, -22589), (0x3c, -41827)])
  ]

end Erdos23Certificate101To102H8Group42
