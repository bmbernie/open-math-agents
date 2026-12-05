import IntegerProfileGapReplay
import DegreePrunedRootReplay

namespace Erdos23Certificate100H8SmallGroup28
open Erdos23Enumeration
set_option maxHeartbeats 0
set_option maxRecDepth 12000

def group : EvaluatedRootGroup 25 8 100 100 :=
  EvaluatedRootGroup.prunedPair (k := 6) 0x4d [
    (36721188396072870560640000000000000, PairScoredRow.ofCut 0x4d 0x3e 0x200010127 0x0),
    (21922594610543110116864000, PairScoredRow.ofMoment 0x4d [(0x0, -28077), (0x1, -17075), (0x2, -4841), (0x4, -6283), (0x5, -12921), (0x8, -24944), (0xa, -7453), (0xc, -4977), (0x10, -24944), (0x12, -7453), (0x14, -4977), (0x18, 7554), (0x1a, 12699), (0x1c, 27417), (0x20, -14269), (0x21, -15176), (0x22, -2306), (0x24, 732), (0x25, 17511), (0x28, 18703), (0x2a, 39979), (0x2c, 21132), (0x30, 18703), (0x32, 39979), (0x34, 21132), (0x38, -3767), (0x3a, 27649), (0x3c, -907)]),
    (46248521401626703036416000, PairScoredRow.ofMoment 0x4d [(0x0, -13114), (0x1, -38039), (0x2, 4923), (0x4, 9225), (0x5, -19591), (0x8, 13659), (0xa, 30337), (0xc, -1925), (0x10, 13659), (0x12, 30337), (0x14, -1925), (0x18, -16842), (0x1a, 3593), (0x1c, -7310), (0x20, 17130), (0x21, -14273), (0x22, 26593), (0x24, 20704), (0x25, -21421), (0x28, -9322), (0x2a, -895), (0x2c, -11542), (0x30, -9322), (0x32, -895), (0x34, -11542), (0x38, -61), (0x3a, 16836), (0x3c, 49996)])
  ]

end Erdos23Certificate100H8SmallGroup28
