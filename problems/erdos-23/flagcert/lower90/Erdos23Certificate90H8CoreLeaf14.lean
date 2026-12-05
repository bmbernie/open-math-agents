import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos14 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 3, 2, 4, 5], [0, 1, 2, 3, 4, 5]]

def data14 : List (Nat × (OutsideKey → Int)) :=
  [(154329035366239493760000000000000, edgePair 25 (matrix 6 0xd) (-1) (-180)), (9492980504926343040000000000000, cutPair 25 (matrix 6 0xd) 0xc 0x537042704270006 0x0), (11901986235943816320000000000000, cutPair 25 (matrix 6 0xd) 0xc 0x426042604260426 0x0)]
def g14 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd) data14

def tg14 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xd autos14) data14

end Erdos23Certificate90H8Core
