import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos12 : List (List (Fin 6)) := [[0, 2, 1, 4, 3, 5], [0, 1, 2, 4, 3, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data12 : List (Nat × (OutsideKey → Int)) :=
  [(269086327548975256320000000000000, edgePair 25 (matrix 6 0x4c) (-1) (-180)), (5659156060942063680000000000000, cutPair 25 (matrix 6 0x4c) 0x3c 0xe0004042f 0x0), (350515851297346627200000000000000, cutPair 25 (matrix 6 0x4c) 0x3f 0x100010117 0x0)]
def g12 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4c) data12

def tg12 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4c autos12) data12

end Erdos23Certificate90H8Core
