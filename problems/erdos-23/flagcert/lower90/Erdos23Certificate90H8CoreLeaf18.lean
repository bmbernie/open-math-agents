import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos18 : List (List (Fin 6)) := [[0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data18 : List (Nat × (OutsideKey → Int)) :=
  [(57141132283791198720000000000000, edgePair 25 (matrix 6 0x5e) 1 180), (114952691531660209920000000000000, cutPair 25 (matrix 6 0x5e) 0x33 0x111110001115 0x0)]
def g18 (A : Matrix 8) : Int := pairScore A (matrix 6 0x5e) data18

def tg18 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x5e autos18) data18

end Erdos23Certificate90H8Core
