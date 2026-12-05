import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos24 : List (List (Fin 6)) := [[5, 4, 3, 2, 1, 0], [4, 5, 3, 1, 2, 0], [5, 3, 4, 2, 0, 1], [3, 5, 4, 0, 2, 1], [4, 3, 5, 1, 0, 2], [3, 4, 5, 0, 1, 2], [2, 1, 0, 5, 4, 3], [1, 2, 0, 4, 5, 3], [2, 0, 1, 5, 3, 4], [0, 2, 1, 3, 5, 4], [1, 0, 2, 4, 3, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK24 : autos24 = prunedRoots (matrix 6 0xd70) (matrix 6 0xd70) := by decide +kernel

def data24 : List (Nat × (OutsideKey → Int)) :=
  [(88219428953572224000, momentPair 25 6 [(0x1, -29321), (0x2, -29321), (0x3, -11195), (0x4, -29321), (0x5, -11195), (0x6, -11195), (0x7, -45220), (0x8, 29321), (0x10, 29321), (0x18, 11195), (0x20, 29321), (0x28, 11195), (0x30, 11195), (0x38, 45220)]), (137372353275193344000, momentPair 25 6 [(0x1, -32278), (0x2, -32278), (0x3, 21655), (0x4, -32278), (0x5, 21655), (0x6, 21655), (0x7, -21624), (0x8, 32278), (0x10, 32278), (0x18, -21655), (0x20, 32278), (0x28, -21655), (0x30, -21655), (0x38, 21624)]), (3420232214887724544000, momentPair 25 6 [(0x1, -24298), (0x2, -24298), (0x3, -16330), (0x4, -24298), (0x5, -16330), (0x6, -16330), (0x7, -49283), (0x8, 24298), (0x10, 24298), (0x18, 16330), (0x20, 24298), (0x28, 16330), (0x30, 16330), (0x38, 49283)])]
def g24 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd70) data24

def tg24 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xd70 autos24) data24

end Erdos23Certificate101To102H8Core
