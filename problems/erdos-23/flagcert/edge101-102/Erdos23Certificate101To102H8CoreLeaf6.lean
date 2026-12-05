import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos6 : List (List (Fin 6)) := [[0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK6 : autos6 = prunedRoots (matrix 6 0x4d) (matrix 6 0x4d) := by decide +kernel

def data6 : List (Nat × (OutsideKey → Int)) :=
  [(22615024075428153600000000000000, edgePair 25 (matrix 6 0x4d) 1 202), (26778867395749983360000000000000, cutPair 25 (matrix 6 0x4d) 0x1 0x1515153515141410 0x0), (4410895245711736320000000000000, cutPair 25 (matrix 6 0x4d) 0x1c 0x404043700040406 0x0)]
def g6 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4d) data6

def tg6 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4d autos6) data6

end Erdos23Certificate101To102H8Core
