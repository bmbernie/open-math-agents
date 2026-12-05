import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos11 : List (List (Fin 6)) := [[3, 2, 1, 0, 5, 4], [3, 1, 2, 0, 5, 4], [2, 3, 0, 1, 5, 4], [2, 0, 3, 1, 5, 4], [1, 3, 0, 2, 5, 4], [1, 0, 3, 2, 5, 4], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 5, 4], [3, 2, 1, 0, 4, 5], [3, 1, 2, 0, 4, 5], [2, 3, 0, 1, 4, 5], [2, 0, 3, 1, 4, 5], [1, 3, 0, 2, 4, 5], [1, 0, 3, 2, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data11 : List (Nat × (OutsideKey → Int)) :=
  [(50446195324442628480000000000000, edgePair 25 (matrix 6 0xc) 1 180), (188085079964445048000000000000000, cutPair 25 (matrix 6 0xc) 0x0 0x153f153e153e1428 0x0)]
def g11 (A : Matrix 8) : Int := pairScore A (matrix 6 0xc) data11

def tg11 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xc autos11) data11

end Erdos23Certificate90H8Core
