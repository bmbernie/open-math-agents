import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos17 : List (List (Fin 6)) := [[3, 2, 1, 0, 5, 4], [2, 3, 1, 0, 5, 4], [3, 2, 0, 1, 5, 4], [2, 3, 0, 1, 5, 4], [1, 0, 3, 2, 5, 4], [0, 1, 3, 2, 5, 4], [1, 0, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], [3, 2, 1, 0, 4, 5], [2, 3, 1, 0, 4, 5], [3, 2, 0, 1, 4, 5], [2, 3, 0, 1, 4, 5], [1, 0, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data17 : List (Nat × (OutsideKey → Int)) :=
  [(11320821380570375520000000000000, edgePair 25 (matrix 6 0x1e) 1 180), (47447106213770147808000, momentPair 25 6 [(0x10, 27579), (0x11, 29362), (0x12, 29362), (0x13, 19885), (0x14, 29362), (0x18, 29362), (0x1c, 19885), (0x20, -27579), (0x21, -29362), (0x22, -29362), (0x23, -19885), (0x24, -29362), (0x28, -29362), (0x2c, -19885)])]
def g17 (A : Matrix 8) : Int := pairScore A (matrix 6 0x1e) data17

def tg17 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x1e autos17) data17

end Erdos23Certificate90H8Core
