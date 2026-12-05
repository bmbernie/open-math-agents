import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos13 : List (List (Fin 6)) := [[1, 0, 3, 2, 5, 4], [0, 1, 2, 3, 4, 5]]
theorem autOK13 : autos13 = prunedRoots (matrix 6 0x4ad) (matrix 6 0x4ad) := by decide +kernel

def data13 : List (Nat × (OutsideKey → Int)) :=
  [(11884318706948244480000000000000, edgePair 25 (matrix 6 0x4ad) 1 202), (17333665524054190080000000000000, cutPair 25 (matrix 6 0x4ad) 0x3 0x111051101310110 0x0), (18161221973584314240000000000000, cutPair 25 (matrix 6 0x4ad) 0x2a 0x10000001330033 0x0), (2214604346031044352000, momentPair 25 6 [(0x1, -20810), (0x2, 20810), (0x4, -21976), (0x5, -34579), (0x8, 21976), (0xa, 34579), (0x10, 1863), (0x11, -13706), (0x14, -14316), (0x15, -42887), (0x18, 22572), (0x20, -1863), (0x22, 13706), (0x24, -22572), (0x28, 14316), (0x2a, 42887), (0x34, -11971), (0x38, 11971)])]
def g13 (A : Matrix 8) : Int := pairScore A (matrix 6 0x4ad) data13

def tg13 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0x4ad autos13) data13

end Erdos23Certificate101To102H8Core
