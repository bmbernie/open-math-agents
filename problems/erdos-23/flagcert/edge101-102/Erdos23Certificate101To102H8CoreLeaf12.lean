import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos12 : List (List (Fin 6)) := [[4, 3, 2, 1, 0, 5], [3, 4, 1, 2, 0, 5], [4, 2, 3, 0, 1, 5], [2, 4, 0, 3, 1, 5], [3, 1, 4, 0, 2, 5], [1, 3, 0, 4, 2, 5], [2, 0, 4, 1, 3, 5], [0, 2, 1, 4, 3, 5], [1, 0, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK12 : autos12 = prunedRoots (matrix 6 0xec) (matrix 6 0xec) := by decide +kernel

def data12 : List (Nat × (OutsideKey → Int)) :=
  [(5409926509885261056000000000000, edgePair 25 (matrix 6 0xec) 1 202), (868413292816927334400, momentPair 25 6 [(0x1, 31643), (0x2, 9165), (0x3, 32260), (0x4, 10392), (0x5, 33230), (0x8, -25979), (0xa, -13292), (0x10, -25221), (0x14, -11723), (0x18, -40475), (0x21, 14765), (0x22, 4277), (0x23, 26921), (0x24, 4849), (0x25, 27730), (0x28, -12122), (0x2a, -11092), (0x30, -11769), (0x34, -9783), (0x38, -33776)])]
def g12 (A : Matrix 8) : Int := pairScore A (matrix 6 0xec) data12

def tg12 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xec autos12) data12

end Erdos23Certificate101To102H8Core
