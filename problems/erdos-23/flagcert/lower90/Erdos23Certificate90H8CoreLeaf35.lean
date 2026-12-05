import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos35 : List (List (Fin 6)) := [[3, 5, 4, 0, 2, 1], [3, 4, 5, 0, 1, 2], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 4, 5]]

def data35 : List (Nat × (OutsideKey → Int)) :=
  [(319294275364470954240000000000000, edgePair 25 (matrix 6 0xd78) 1 180), (10620482464417883904000, momentPair 25 6 [(0x1, -22769), (0x2, -12286), (0x3, 14844), (0x4, -12286), (0x5, 14844), (0x6, 23382), (0x7, -56500), (0x8, 22769), (0x10, 12286), (0x18, -14844), (0x20, 12286), (0x28, -14844), (0x30, -23382), (0x38, 56500)])]
def g35 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd78) data35

def tg35 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xd78 autos35) data35

end Erdos23Certificate90H8Core
