import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos15 : List (List (Fin 6)) := [[0, 1, 2, 5, 4, 3], [0, 1, 2, 4, 5, 3], [0, 1, 2, 5, 3, 4], [0, 1, 2, 3, 5, 4], [0, 1, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data15 : List (Nat × (OutsideKey → Int)) :=
  [(68843453920178192640000000000000, edgePair 25 (matrix 6 0x44d) 1 180)]
def g15 (A : Matrix 8) : Int := pairScore A (matrix 6 0x44d) data15

def tg15 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x44d autos15) data15

end Erdos23Certificate90H8Core
