import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos27 : List (List (Fin 6)) := [[0, 1, 2, 5, 4, 3], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], [0, 1, 2, 3, 5, 4], [0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK27 : autos27 = prunedRoots (matrix 6 0x44d) (matrix 6 0x44d) := by decide +kernel

def data27 : List (Nat × (OutsideKey → Int)) :=
  [(6093927927581155200000000000000, cutPair 25 (matrix 6 0x44d) 0x5 0x1505050505050504 0x0)]
def g27 (A : Matrix 8) : Int := pairScore A (matrix 6 0x44d) data27

def tg27 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x44d autos27) data27

end Erdos23Certificate101To102H8Core
