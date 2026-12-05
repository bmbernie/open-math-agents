import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos8 : List (List (Fin 6)) := [[0, 3, 2, 1, 5, 4], [0, 2, 3, 1, 5, 4], [0, 3, 1, 2, 5, 4], [0, 1, 3, 2, 5, 4], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 4, 5], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], [0, 1, 3, 2, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data8 : List (Nat × (OutsideKey → Int)) :=
  [(98373623192878682880000000000000, edgePair 25 (matrix 6 0xb) (-1) (-180))]
def g8 (A : Matrix 8) : Int := pairScore A (matrix 6 0xb) data8

def tg8 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xb autos8) data8

end Erdos23Certificate90H8Core
