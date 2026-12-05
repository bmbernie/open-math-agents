import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos21 : List (List (Fin 6)) := [[1, 0, 5, 4, 3, 2], [1, 0, 4, 5, 3, 2], [1, 0, 5, 4, 2, 3], [1, 0, 4, 5, 2, 3], [0, 1, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK21 : autos21 = prunedRoots (matrix 6 0x455) (matrix 6 0x455) := by decide +kernel

def data21 : List (Nat × (OutsideKey → Int)) :=
  [(20388754007684647200000000000000, cutPair 25 (matrix 6 0x455) 0x3 0x1115111111113110 0x0)]
def g21 (A : Matrix 8) : Int := pairScore A (matrix 6 0x455) data21

def tg21 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x455 autos21) data21

end Erdos23Certificate101To102H8Core
