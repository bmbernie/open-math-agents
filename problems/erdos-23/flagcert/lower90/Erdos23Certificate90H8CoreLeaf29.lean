import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos29 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [0, 1, 2, 3, 4, 5]]

def data29 : List (Nat × (OutsideKey → Int)) :=
  [(15812262362707937280000000000000, edgePair 25 (matrix 6 0x4ad) 1 180), (126900636821436360960000000000000, cutPair 25 (matrix 6 0x4ad) 0x3 0x111051101310110 0x0), (56743231356678303360000000000000, cutPair 25 (matrix 6 0x4ad) 0x15 0x101051500000504 0x0), (25537033804523028480000000000000, cutPair 25 (matrix 6 0x4ad) 0xa 0x111051500220022 0x0)]
def g29 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ad) data29

def tg29 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4ad autos29) data29

end Erdos23Certificate90H8Core
