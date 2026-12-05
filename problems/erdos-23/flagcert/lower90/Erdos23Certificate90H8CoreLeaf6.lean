import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def data6 : List (Nat × (OutsideKey → Int)) :=
  [(1146090127662561312000000000000, edgePair 25 (matrix 6 0x0) (-1) (-180)), (20347770264366338640000000000000, cutPair 25 (matrix 6 0x0) 0x0 0xfffffffefffefee8 0x0)]
def g6 (A : Matrix 8) : Int := pairScore A (matrix 6 0x0) data6

end Erdos23Certificate90H8Core
