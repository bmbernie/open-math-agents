import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos52 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [1, 0, 2, 3, 5, 4], [0, 1, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data52 : List (Nat × (OutsideKey → Int)) :=
  [(115331124048585984000, momentPair 25 6 [(0x4, -18571), (0x5, 15874), (0x6, 15874), (0x8, 18571), (0x9, -15874), (0xa, -15874), (0x14, 40705), (0x15, 11357), (0x18, -40705), (0x19, -11357), (0x24, 40705), (0x26, 11357), (0x28, -40705), (0x2a, -11357), (0x34, 24073), (0x38, -24073)])]
def g52 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4a1) data52

def tg52 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4a1 autos52) data52

end Erdos23Certificate90H8Core
