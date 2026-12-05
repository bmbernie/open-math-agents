import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos5 : List (List (Fin 5)) := [[1, 0, 2, 4, 3], [0, 1, 2, 3, 4]]

def data5 (A : Matrix 8) : List (Nat × (List (Fin 8) → Int)) :=
  [(84947259859367875200000000000000, fun root => edgeTerm A root (matrix 5 0x56) (-1) 20 (-180))]
def g5 (A : Matrix 8) : Int := plainScore A (matrix 5 0x56) (data5 A)

def tg5 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  plainFromRoots (taggedRoots tags 0x56 autos5) 5 (data5 A)

end Erdos23Certificate90H8Core
