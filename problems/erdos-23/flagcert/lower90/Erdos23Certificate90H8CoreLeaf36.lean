import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate103R1H8CoreTagModelData

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos36 : List (List (Fin 6)) := [[4, 3, 5, 1, 0, 2], [3, 4, 5, 1, 0, 2], [4, 3, 5, 0, 1, 2], [3, 4, 5, 0, 1, 2], [1, 0, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]

def data36 : List (Nat × (OutsideKey → Int)) :=
  [(186618029400606767040000000000000, edgePair 25 (matrix 6 0xdf8) (-1) (-180)), (342951478214254176960000000000000, cutPair 25 (matrix 6 0xdf8) 0x25 0x10000000101014c 0x0), (43073655801615220320000000000000, cutPair 25 (matrix 6 0xdf8) 0x7 0x101010101010101 0x0), (60461351094574473120000000000000, cutPair 25 (matrix 6 0xdf8) 0x2c 0x10100000101008e 0x0)]
def g36 (A : Matrix 8) : Int := pairScore A (matrix 6 0xdf8) data36

def tg36 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xdf8 autos36) data36

end Erdos23Certificate90H8Core
