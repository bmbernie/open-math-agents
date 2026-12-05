import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos17 : List (List (Fin 6)) := [[0, 2, 1, 4, 3, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK17 : autos17 = prunedRoots (matrix 6 0x4a3) (matrix 6 0x4a3) := by decide +kernel

def data17 : List (Nat × (OutsideKey → Int)) :=
  [(29652335442189250560000000000000, cutPair 25 (matrix 6 0x4a3) 0x1 0x111055403110540 0x0), (13606521259303969920000000000000, cutPair 25 (matrix 6 0x4a3) 0x34 0x40402000746 0x0), (157540163107928832000, momentPair 25 6 [(0x0, -563), (0x1, 828), (0x2, 9024), (0x4, 9024), (0x6, 35309), (0x8, -17140), (0x9, -5337), (0xa, -18146), (0x10, -17140), (0x11, -5337), (0x14, -18146), (0x18, -30146), (0x19, -30584), (0x20, 14715), (0x22, 41974), (0x24, 41974), (0x26, 11234), (0x28, -14047), (0x2a, 15818), (0x30, -14047), (0x34, 15818), (0x38, -26090)])]
def g17 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4a3) data17

def tg17 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4a3 autos17) data17

end Erdos23Certificate101To102H8Core
