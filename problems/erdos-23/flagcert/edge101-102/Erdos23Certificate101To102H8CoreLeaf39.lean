import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos39 : List (List (Fin 6)) := [[0, 3, 2, 1, 5, 4], [0, 2, 3, 1, 5, 4], [0, 3, 1, 2, 5, 4], [0, 1, 3, 2, 5, 4], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 5, 4], [0, 3, 2, 1, 4, 5], [0, 2, 3, 1, 4, 5], [0, 3, 1, 2, 4, 5], [0, 1, 3, 2, 4, 5], [0, 2, 1, 3, 4, 5], [0, 1, 2, 3, 4, 5]]
theorem autOK39 : autos39 = prunedRoots (matrix 6 0xb) (matrix 6 0xb) := by decide +kernel

def data39 : List (Nat × (OutsideKey → Int)) :=
  [(4310329244563077120000000000000, cutPair 25 (matrix 6 0xb) 0x3e 0x200020117 0x0), (414039072877702272000, momentPair 25 6 [(0x0, -12825), (0x1, -1412), (0x2, -4426), (0x4, -4426), (0x6, 14638), (0x8, -4426), (0xa, 14638), (0xc, 14638), (0xe, -5253), (0x10, -25330), (0x11, -6263), (0x12, -21359), (0x14, -21359), (0x16, 25427), (0x18, -21359), (0x1a, 25427), (0x1c, 25427), (0x1e, 21493), (0x20, -25330), (0x21, -6263), (0x22, -21359), (0x24, -21359), (0x26, 25427), (0x28, -21359), (0x2a, 25427), (0x2c, 25427), (0x2e, 21493), (0x30, 532), (0x31, 5056), (0x32, -6012), (0x34, -6012), (0x36, 102), (0x38, -6012), (0x3a, 102), (0x3c, 102), (0x3e, 8242)])]
def g39 (A : Matrix 8) : Int := pairScore A (matrix 6 0xb) data39

def tg39 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xb autos39) data39

end Erdos23Certificate101To102H8Core
