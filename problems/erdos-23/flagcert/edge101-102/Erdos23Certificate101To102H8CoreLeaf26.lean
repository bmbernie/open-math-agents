import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos26 : List (List (Fin 6)) := [[0, 2, 1, 5, 4, 3], [0, 1, 2, 5, 4, 3], [0, 2, 1, 4, 5, 3], [0, 1, 2, 4, 5, 3], [0, 2, 1, 5, 3, 4], [0, 1, 2, 5, 3, 4], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 5, 4], [0, 2, 1, 4, 3, 5], [0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK26 : autos26 = prunedRoots (matrix 6 0x3) (matrix 6 0x3) := by decide +kernel

def data26 : List (Nat × (OutsideKey → Int)) :=
  [(2235842424954008640000000000000, cutPair 25 (matrix 6 0x3) 0x39 0x40405440545455 0x0), (2532316474643820480000000000000, cutPair 25 (matrix 6 0x3) 0x3e 0x2020202020203 0x0), (197796968477361792000, momentPair 25 6 [(0x0, -4284), (0x1, -14829), (0x2, -16619), (0x4, -16619), (0x6, 17253), (0x8, 16266), (0x9, 14640), (0xa, -2813), (0xc, -2813), (0xe, -5610), (0x10, 16266), (0x11, 14640), (0x12, -2813), (0x14, -2813), (0x16, -5610), (0x18, -2683), (0x19, 1643), (0x1a, 16291), (0x1c, 16291), (0x1e, -33659), (0x20, 16266), (0x21, 14640), (0x22, -2813), (0x24, -2813), (0x26, -5610), (0x28, -2683), (0x29, 1643), (0x2a, 16291), (0x2c, 16291), (0x2e, -33659), (0x30, -2683), (0x31, 1643), (0x32, 16291), (0x34, 16291), (0x36, -33659), (0x38, 6248), (0x39, 3538), (0x3a, 33418), (0x3c, 33418), (0x3e, 5199)])]
def g26 (A : Matrix 8) : Int := pairScore A (matrix 6 0x3) data26

def tg26 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x3 autos26) data26

end Erdos23Certificate101To102H8Core
