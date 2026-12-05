import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos25 : List (List (Fin 6)) := [[0, 1, 4, 3, 2, 5], [0, 1, 3, 4, 2, 5], [0, 1, 4, 2, 3, 5], [0, 1, 2, 4, 3, 5], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data25 : List (Nat × (OutsideKey → Int)) :=
  [(224100963913754188800000000000000, edgePair 25 (matrix 6 0x4de) 1 180), (11078205902799235200000000000000, cutPair 25 (matrix 6 0x4de) 0x23 0x1000000011111115 0x0)]
def g25 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4de) data25

def tg25 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4de autos25) data25

end Erdos23Certificate90H8Core
