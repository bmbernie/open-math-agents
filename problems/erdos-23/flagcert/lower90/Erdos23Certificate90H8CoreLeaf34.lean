import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos34 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data34 : List (Nat × (OutsideKey → Int)) :=
  [(261003990646542528000000000000000, edgePair 25 (matrix 6 0xcec) (-1) (-180)), (398392154854303800960000000000000, cutPair 25 (matrix 6 0xcec) 0x35 0x10001000515 0x0)]
def g34 (A : Matrix 8) : Int := pairScore A (matrix 6 0xcec) data34

def tg34 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xcec autos34) data34

end Erdos23Certificate90H8Core
