import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def data1 : List (Nat × (OutsideKey → Int)) :=
  [(40106725613738784000000000000, edgePair 25 (matrix 6 0x0) 1 202), (317194591609360080000000000000, cutPair 25 (matrix 6 0x0) 0x3f 0x1100111177 0x0)]
def g1 (A : Matrix 8) : Int := pairScore A (matrix 6 0x0) data1

end Erdos23Certificate101To102H8Core
