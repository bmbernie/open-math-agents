import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos38 : List (List (Fin 6)) := [[0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 4, 5]]
theorem autOK38 : autos38 = prunedRoots (matrix 6 0x456) (matrix 6 0x456) := by decide +kernel

def data38 : List (Nat × (OutsideKey → Int)) :=
  [(10861690110851010816000, momentPair 25 6 [(0x10, -37708), (0x12, -32439), (0x14, -20960), (0x18, -17259), (0x1c, -42292), (0x20, 37708), (0x22, 32439), (0x24, 20960), (0x28, 17259), (0x2c, 42292)]), (6252690910046853888000, momentPair 25 6 [(0x0, -8740), (0x1, 35830), (0x2, -7568), (0x3, -4560), (0x4, 4995), (0x8, -11879), (0x9, 4411), (0xc, -2128), (0x10, -7269), (0x12, -37783), (0x14, 31479), (0x18, -13034), (0x1c, 31714), (0x20, -7269), (0x22, -37783), (0x24, 31479), (0x28, -13034), (0x2c, 31714), (0x30, -14912), (0x32, 10636), (0x34, 9378), (0x38, -13450), (0x3c, -21756)])]
def g38 (A : Matrix 8) : Int := pairScore A (matrix 6 0x456) data38

def tg38 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x456 autos38) data38

end Erdos23Certificate101To102H8Core
