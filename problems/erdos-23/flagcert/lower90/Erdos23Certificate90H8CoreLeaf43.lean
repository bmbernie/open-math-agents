import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos43 : List (List (Fin 6)) := [[0, 2, 1, 4, 3, 5], [0, 1, 2, 3, 4, 5]]

def data43 : List (Nat × (OutsideKey → Int)) :=
  [(2023372290815124480000000000000, cutPair 25 (matrix 6 0x4a3) 0xb 0x111011101110111 0x0)]
def g43 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4a3) data43

def tg43 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4a3 autos43) data43

end Erdos23Certificate90H8Core
