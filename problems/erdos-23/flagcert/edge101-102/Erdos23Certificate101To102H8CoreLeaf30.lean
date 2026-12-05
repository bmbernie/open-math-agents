import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos30 : List (List (Fin 6)) := [[1, 0, 2, 3, 5, 4], [0, 1, 2, 3, 5, 4], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK30 : autos30 = prunedRoots (matrix 6 0xce6) (matrix 6 0xce6) := by decide +kernel

def data30 : List (Nat × (OutsideKey → Int)) :=
  [(26518432757366753280000000000000, cutPair 25 (matrix 6 0xce6) 0x34 0x10001000f0f 0x0)]
def g30 (A : Matrix 8) : Int := pairScore A (matrix 6 0xce6) data30

def tg30 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xce6 autos30) data30

end Erdos23Certificate101To102H8Core
