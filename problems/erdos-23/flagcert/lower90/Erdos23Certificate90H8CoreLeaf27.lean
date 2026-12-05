import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos27 : List (List (Fin 6)) := [[4, 3, 2, 1, 0, 5], [3, 4, 1, 2, 0, 5], [4, 2, 3, 0, 1, 5], [2, 4, 0, 3, 1, 5], [3, 1, 4, 0, 2, 5], [1, 3, 0, 4, 2, 5], [2, 0, 4, 1, 3, 5], [0, 2, 1, 4, 3, 5], [1, 0, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data27 : List (Nat × (OutsideKey → Int)) :=
  [(8630652480057425664000000000000, edgePair 25 (matrix 6 0xec) 1 180)]
def g27 (A : Matrix 8) : Int := pairScore A (matrix 6 0xec) data27

def tg27 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xec autos27) data27

end Erdos23Certificate90H8Core
