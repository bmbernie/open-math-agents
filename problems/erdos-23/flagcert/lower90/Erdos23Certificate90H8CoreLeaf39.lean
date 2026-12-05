import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos39 : List (List (Fin 6)) := [[5, 4, 3, 2, 1, 0], [4, 5, 3, 1, 2, 0], [5, 3, 4, 2, 0, 1], [3, 5, 4, 0, 2, 1], [4, 3, 5, 1, 0, 2], [3, 4, 5, 0, 1, 2], [2, 1, 0, 5, 4, 3], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [0, 2, 1, 3, 5, 4], [1, 0, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data39 : List (Nat × (OutsideKey → Int)) :=
  [(128451251080003420800000000000000, cutPair 25 (matrix 6 0xd70) 0x9 0x1010011000500d4 0x0)]
def g39 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd70) data39

def tg39 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xd70 autos39) data39

end Erdos23Certificate90H8Core
