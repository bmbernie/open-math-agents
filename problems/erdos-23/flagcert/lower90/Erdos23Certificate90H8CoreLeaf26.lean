import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos26 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [0, 1, 2, 3, 4, 5]]

def data26 : List (Nat × (OutsideKey → Int)) :=
  [(397926049047812651520000000000000, edgePair 25 (matrix 6 0x4ac) (-1) (-180)), (155062971520925973120000000000000, cutPair 25 (matrix 6 0x4ac) 0x3 0x111051101310110 0x0), (16056262090397612160000000000000, cutPair 25 (matrix 6 0x4ac) 0x3 0x111051001310510 0x0), (60101587964687068800000000000000, cutPair 25 (matrix 6 0x4ac) 0x3c 0x100050003000f 0x0), (34331119732205936640000000000000, cutPair 25 (matrix 6 0x4ac) 0x27 0x101010101030103 0x0)]
def g26 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ac) data26

def tg26 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4ac autos26) data26

end Erdos23Certificate90H8Core
