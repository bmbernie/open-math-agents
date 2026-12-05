import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos9 : List (List (Fin 6)) := [[0, 4, 3, 2, 1, 5], [0, 3, 4, 2, 1, 5], [0, 4, 2, 3, 1, 5], [0, 2, 4, 3, 1, 5], [0, 3, 2, 4, 1, 5], [0, 2, 3, 4, 1, 5], [0, 4, 3, 1, 2, 5], [0, 3, 4, 1, 2, 5], [0, 4, 1, 3, 2, 5], [0, 1, 4, 3, 2, 5], [0, 3, 1, 4, 2, 5], [0, 1, 3, 4, 2, 5], [0, 4, 2, 1, 3, 5], [0, 2, 4, 1, 3, 5], [0, 4, 1, 2, 3, 5], [0, 1, 4, 2, 3, 5], [0, 2, 1, 4, 3, 5], [0, 1, 2, 4, 3, 5], [0, 3, 2, 1, 4, 5], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], [0, 1, 3, 2, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data9 : List (Nat × (OutsideKey → Int)) :=
  [(24007853408652146880000000000000, edgePair 25 (matrix 6 0x4b) 1 180), (25884108792047610720000000000000, cutPair 25 (matrix 6 0x4b) 0x1e 0x115155700000002 0x0)]
def g9 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4b) data9

def tg9 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4b autos9) data9

end Erdos23Certificate90H8Core
