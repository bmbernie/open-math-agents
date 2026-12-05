import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos28 : List (List (Fin 6)) := [[0, 2, 1, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data28 : List (Nat × (OutsideKey → Int)) :=
  [(16110438599576724480000000000000, edgePair 25 (matrix 6 0x4ec) (-1) (-180)), (128149690034146556160000000000000, cutPair 25 (matrix 6 0x4ec) 0x34 0x10005000100052a 0x0), (386557258271655461760000000000000, cutPair 25 (matrix 6 0x4ec) 0x3c 0x100050001000f 0x0), (34348435084543789440000000000000, cutPair 25 (matrix 6 0x4ec) 0x18 0x11105150000002a 0x0)]
def g28 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ec) data28

def tg28 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4ec autos28) data28

end Erdos23Certificate90H8Core
