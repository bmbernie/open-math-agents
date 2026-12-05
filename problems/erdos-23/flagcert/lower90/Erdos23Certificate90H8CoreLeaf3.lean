import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos3 : List (List (Fin 5)) := [[0, 2, 1, 4, 3], [0, 1, 2, 4, 3], [0, 2, 1, 3, 4], [0, 1, 2, 3, 4]]

def data3 (A : Matrix 8) : List (Nat × (List (Fin 8) → Int)) :=
  [(17909630882383806720000000000000, fun root => edgeTerm A root (matrix 5 0x4c) (-1) 20 (-180))]
def g3 (A : Matrix 8) : Int := plainScore A (matrix 5 0x4c) (data3 A)

def tg3 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  plainFromRoots (taggedRoots tags 0x4c autos3) 5 (data3 A)

end Erdos23Certificate90H8Core
