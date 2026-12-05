import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos20 : List (List (Fin 6)) := [[0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 4, 5]]

def data20 : List (Nat × (OutsideKey → Int)) :=
  [(282083172317657948160000000000000, edgePair 25 (matrix 6 0x456) 1 180)]
def g20 (A : Matrix 8) : Int := pairScore A (matrix 6 0x456) data20

def tg20 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x456 autos20) data20

end Erdos23Certificate90H8Core
