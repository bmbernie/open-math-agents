import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos4 : List (List (Fin 5)) := [[0, 1, 2, 4, 3], [0, 1, 2, 3, 4]]

def data4 (A : Matrix 8) : List (Nat × (List (Fin 8) → Int)) :=
  [(32811810065436124800000000000000, fun root => edgeTerm A root (matrix 5 0x4d) 1 20 180)]
def g4 (A : Matrix 8) : Int := plainScore A (matrix 5 0x4d) (data4 A)

def tg4 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  plainFromRoots (taggedRoots tags 0x4d autos4) 5 (data4 A)

end Erdos23Certificate90H8Core
