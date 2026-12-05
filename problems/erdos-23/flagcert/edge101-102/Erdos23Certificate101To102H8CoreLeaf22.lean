import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos22 : List (List (Fin 6)) := [[3, 5, 4, 0, 2, 1], [3, 4, 5, 0, 1, 2], [0, 2, 1, 3, 5, 4], [0, 1, 2, 3, 4, 5]]
theorem autOK22 : autos22 = prunedRoots (matrix 6 0xd78) (matrix 6 0xd78) := by decide +kernel

def data22 : List (Nat × (OutsideKey → Int)) :=
  [(9208304373270119040000000000000, cutPair 25 (matrix 6 0xd78) 0x9 0x1010011000500d4 0x0), (292669371116115840000, momentPair 25 6 [(0x0, -32956), (0x1, 5291), (0x2, -7013), (0x3, -24544), (0x4, -7013), (0x5, -24544), (0x6, -31562), (0x7, 44191), (0x8, 5291), (0x10, -7013), (0x12, 13294), (0x18, -24544), (0x20, -7013), (0x24, 13294), (0x28, -24544), (0x30, -31562), (0x38, 44191)]), (6896768914108047744000, momentPair 25 6 [(0x1, -16926), (0x2, 27794), (0x3, 2415), (0x4, 27794), (0x5, 2415), (0x6, 45303), (0x7, 33234), (0x8, 16926), (0x10, -27794), (0x18, -2415), (0x20, -27794), (0x28, -2415), (0x30, -45303), (0x38, -33234)]), (4367572086202706304000, momentPair 25 6 [(0x1, -38443), (0x2, 8041), (0x3, -32852), (0x4, 8041), (0x5, -32852), (0x6, 4805), (0x7, -34804), (0x8, 38443), (0x10, -8041), (0x18, 32852), (0x20, -8041), (0x28, 32852), (0x30, -4805), (0x38, 34804)])]
def g22 (A : Matrix 8) : Int := pairScore A (matrix 6 0xd78) data22

def tg22 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xd78 autos22) data22

end Erdos23Certificate101To102H8Core
