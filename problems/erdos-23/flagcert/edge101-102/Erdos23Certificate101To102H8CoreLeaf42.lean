import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos42 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK42 : autos42 = prunedRoots (matrix 6 0x49e) (matrix 6 0x49e) := by decide +kernel

def data42 : List (Nat × (OutsideKey → Int)) :=
  [(3888536876285048064000, momentPair 25 6 [(0x0, 20857), (0x1, 23756), (0x2, 23756), (0x3, 31778), (0x4, 1948), (0x8, 1948), (0xc, -8598), (0x10, 15647), (0x11, 8813), (0x14, -13251), (0x18, -13251), (0x1c, -38213), (0x20, 15647), (0x22, 8813), (0x24, -13251), (0x28, -13251), (0x2c, -38213), (0x30, -17524), (0x34, -22589), (0x38, -22589), (0x3c, -41827)])]
def g42 (A : Matrix 8) : Int := pairScore A (matrix 6 0x49e) data42

def tg42 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x49e autos42) data42

end Erdos23Certificate101To102H8Core
