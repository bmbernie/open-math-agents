import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos7 : List (List (Fin 6)) := [[1, 0, 5, 4, 3, 2], [0, 1, 5, 4, 3, 2], [1, 0, 4, 5, 3, 2], [0, 1, 4, 5, 3, 2], [1, 0, 5, 3, 4, 2], [0, 1, 5, 3, 4, 2], [1, 0, 3, 5, 4, 2], [0, 1, 3, 5, 4, 2], [1, 0, 4, 3, 5, 2], [0, 1, 4, 3, 5, 2], [1, 0, 3, 4, 5, 2], [0, 1, 3, 4, 5, 2], [1, 0, 5, 4, 2, 3], [0, 1, 5, 4, 2, 3], [1, 0, 4, 5, 2, 3], [0, 1, 4, 5, 2, 3], [1, 0, 5, 2, 4, 3], [0, 1, 5, 2, 4, 3], [1, 0, 2, 5, 4, 3], [0, 1, 2, 5, 4, 3], [1, 0, 4, 2, 5, 3], [0, 1, 4, 2, 5, 3], [1, 0, 2, 4, 5, 3], [0, 1, 2, 4, 5, 3], [1, 0, 5, 3, 2, 4], [0, 1, 5, 3, 2, 4], [1, 0, 3, 5, 2, 4], [0, 1, 3, 5, 2, 4], [1, 0, 5, 2, 3, 4], [0, 1, 5, 2, 3, 4], [1, 0, 2, 5, 3, 4], [0, 1, 2, 5, 3, 4], [1, 0, 3, 2, 5, 4], [0, 1, 3, 2, 5, 4], [1, 0, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 3, 4, 2, 5], [0, 1, 3, 4, 2, 5], [1, 0, 4, 2, 3, 5], [0, 1, 4, 2, 3, 5], [1, 0, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5], [1, 0, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data7 : List (Nat × (OutsideKey → Int)) :=
  [(50402212372967495040000000000000, edgePair 25 (matrix 6 0x1) 1 180), (121558789483427918160000000000000, cutPair 25 (matrix 6 0x1) 0x0 0x7777777677767660 0x0)]
def g7 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1) data7

def tg7 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x1 autos7) data7

end Erdos23Certificate90H8Core
