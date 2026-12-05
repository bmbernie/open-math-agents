import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos29 : List (List (Fin 6)) := [[1, 0, 4, 3, 2, 5], [0, 1, 4, 3, 2, 5], [1, 0, 3, 4, 2, 5], [0, 1, 3, 4, 2, 5], [1, 0, 4, 2, 3, 5], [0, 1, 4, 2, 3, 5], [1, 0, 2, 4, 3, 5], [0, 1, 2, 4, 3, 5], [1, 0, 3, 2, 4, 5], [0, 1, 3, 2, 4, 5], [1, 0, 2, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK29 : autos29 = prunedRoots (matrix 6 0xde) (matrix 6 0xde) := by decide +kernel

def data29 : List (Nat × (OutsideKey → Int)) :=
  [(7748170167682042560000000000000, cutPair 25 (matrix 6 0xde) 0x23 0x1000000011111111 0x0), (1135349065691628480000000000000, cutPair 25 (matrix 6 0xde) 0x3 0x1111111f11101000 0x0), (329384584389522816000, momentPair 25 6 [(0x0, -29614), (0x1, -8445), (0x2, -8445), (0x3, -24962), (0x4, 5717), (0x8, 5717), (0xc, 13284), (0x10, 5717), (0x14, 13284), (0x18, 13284), (0x1c, 45213), (0x20, -19568), (0x21, -36150), (0x22, -36150), (0x23, -9459), (0x24, 9718), (0x28, 9718), (0x2c, 9640), (0x30, 9718), (0x34, 9640), (0x38, 9640), (0x3c, 45138)])]
def g29 (A : Matrix 8) : Int := pairScore A (matrix 6 0xde) data29

def tg29 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xde autos29) data29

end Erdos23Certificate101To102H8Core
