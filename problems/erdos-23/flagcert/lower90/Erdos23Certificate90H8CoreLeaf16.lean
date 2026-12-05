import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos16 : List (List (Fin 6)) := [[1, 0, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data16 : List (Nat × (OutsideKey → Int)) :=
  [(520598570308893457920000000000000, edgePair 25 (matrix 6 0x56) (-1) (-180)), (111346930821603818880000000000000, cutPair 25 (matrix 6 0x56) 0x2d 0x105010501050105 0x0)]
def g16 (A : Matrix 8) : Int := pairScore A (matrix 6 0x56) data16

def tg16 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x56 autos16) data16

end Erdos23Certificate90H8Core
