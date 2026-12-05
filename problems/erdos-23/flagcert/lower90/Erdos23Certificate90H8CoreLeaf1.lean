import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos1 : List (List (Fin 4)) := [[1, 0, 3, 2], [0, 1, 3, 2], [1, 0, 2, 3], [0, 1, 2, 3]]

def data1 (A : Matrix 8) : List (Nat × (List (Fin 8) → Int)) :=
  [(16622235414332944704000000000000, fun root => edgeTerm A root (matrix 4 0x1) 1 21 180)]
def g1 (A : Matrix 8) : Int := plainScore A (matrix 4 0x1) (data1 A)

def tg1 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  plainFromRoots (taggedRoots tags 0x1 autos1) 4 (data1 A)

end Erdos23Certificate90H8Core
