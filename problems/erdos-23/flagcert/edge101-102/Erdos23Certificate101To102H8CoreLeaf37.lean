import FlagReplayCoreTagged
import FlagReplayCoreCachedRoots
import Erdos23Certificate101To102H8TagsTagModelData

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def autos37 : List (List (Fin 6)) := [[0, 1, 2, 3, 5, 4], [0, 1, 2, 3, 4, 5]]
theorem autOK37 : autos37 = prunedRoots (matrix 6 0xce2) (matrix 6 0xce2) := by decide +kernel

def data37 : List (Nat × (OutsideKey → Int)) :=
  [(1356742851214544640000, momentPair 25 6 [(0x10, -41795), (0x14, -35442), (0x18, -44688), (0x20, 41795), (0x24, 35442), (0x28, 44688)]), (155506253483395584000, momentPair 25 6 [(0x0, 20953), (0x1, -19416), (0x2, 23545), (0x3, -6244), (0x4, 6598), (0x6, 18419), (0x8, 13937), (0x9, -15388), (0xa, 41557), (0xb, 6265), (0x10, -4208), (0x14, -36547), (0x18, 33126), (0x20, -4208), (0x24, -36547), (0x28, 33126), (0x30, -21307), (0x34, 2990), (0x38, -25419)]), (899807848461156096000, momentPair 25 6 [(0x0, 34172), (0x1, -3966), (0x2, 1797), (0x3, -7236), (0x4, 22663), (0x6, 4685), (0x8, 21773), (0x9, -38811), (0xa, -9278), (0xb, -53725), (0x10, 33851), (0x14, 12176), (0x18, -11441), (0x20, 33851), (0x24, 12176), (0x28, -11441), (0x30, 5822), (0x34, 19108), (0x38, -4846)]), (19259933312454912000, momentPair 25 6 [(0x0, 35887), (0x1, 3527), (0x2, -16474), (0x3, 9673), (0x4, 24339), (0x6, -22064), (0x8, -703), (0x9, 3828), (0xa, 4086), (0xb, -57247), (0x10, 23049), (0x14, 25454), (0x18, -11787), (0x20, 23049), (0x24, 25454), (0x28, -11787), (0x30, 11819), (0x34, -24575), (0x38, 23804)])]
def g37 (A : Matrix 8) : Int := pairScore A (matrix 6 0xce2) data37

def tg37 (A : Matrix 8) (tags : List (RootTag 8)) : Int :=
  pairScoreFromRoots A (taggedRoots tags 0xce2 autos37) data37

end Erdos23Certificate101To102H8Core
