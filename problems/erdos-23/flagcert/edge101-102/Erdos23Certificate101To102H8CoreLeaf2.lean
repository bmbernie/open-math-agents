import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos2 : List (List (Fin 6)) := [[1, 0, 5, 4, 3, 2], [0, 1, 5, 4, 3, 2], [1, 0, 4, 5, 3, 2], [0, 1, 4, 5, 3, 2], [1, 0, 5, 3, 4, 2], [0, 1, 5, 3, 4, 2], [1, 0, 3, 5, 4, 2], [0, 1, 3, 5, 4, 2], [1, 0, 4, 3, 5, 2], [0, 1, 4, 3, 5, 2], [1, 0, 3, 4, 5, 2], [0, 1, 3, 4, 5, 2], [1, 0, 5, 4, 2, 3], [0, 1, 5, 4, 2, 3], [1, 0, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], [1, 0, 5, 2, 4, 3], [0, 1, 5, 2, 4, 3], [1, 0, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], [1, 0, 4, 2, 5, 3], [0, 1, 4, 2, 5, 3], [1, 0, 2, 4, 5, 3], [0, 1, 2, 4, 5, 3], [1, 0, 5, 3, 2, 4], [0, 1, 5, 3, 2, 4], [1, 0, 3, 5, 2, 4], [0, 1, 3, 5, 2, 4], [1, 0, 5, 2, 3, 4], [0, 1, 5, 2, 3, 4], [1, 0, 2, 5, 3, 4], [0, 1, 2, 5, 3, 4], [1, 0, 3, 2, 5, 4], [0, 1, 3, 2, 5, 4], [1, 0, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 3, 4, 2, 5], [0, 1, 3, 4, 2, 5], [1, 0, 4, 2, 3, 5], [0, 1, 4, 2, 3, 5], [1, 0, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5], [1, 0, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK2 : autos2 = prunedRoots (matrix 6 0x1) (matrix 6 0x1) := by decide +kernel

def data2 : List (Nat × (OutsideKey → Int)) :=
  [(1838640959814083040000000000000, edgePair 25 (matrix 6 0x1) 1 202), (2688832096616358000000000000000, cutPair 25 (matrix 6 0x1) 0x0 0x7777777677767660 0x0), (857931686258391360000000000000, cutPair 25 (matrix 6 0x1) 0x3e 0x202022222232323 0x0)]
def g2 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1) data2

def tg2 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x1 autos2) data2

end Erdos23Certificate101To102H8Core
