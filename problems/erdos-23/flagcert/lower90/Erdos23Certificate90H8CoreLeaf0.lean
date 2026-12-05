import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def data0 (A : Matrix 8) : List (Nat × (List (Fin 8) → Int)) :=
  [(846308552195671488000000000000, fun root => edgeTerm A root (matrix 1 0x0) (-1) 24 (-180))]
def g0 (A : Matrix 8) : Int := plainScore A (matrix 1 0x0) (data0 A)

end Erdos23Certificate90H8Core
