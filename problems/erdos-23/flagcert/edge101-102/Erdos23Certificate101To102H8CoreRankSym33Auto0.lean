import Erdos23SingleEdgeRankAction0
import Erdos23Certificate101To102H8CoreLeaf33
import FlagReplayRankGramSymmetry

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def symAuto33_0 : List (Fin 4) := [1, 0, 3, 2]
def rankMap33_0 : Array Nat := #[0, 1, 4, 5, 2, 3, 12, 13, 16, 17, 14, 15, 6, 7, 10, 11, 8, 9, 18, 19, 22, 23, 20, 21, 42, 25, 26, 48, 49, 52, 50, 51, 43, 44, 47, 45, 46, 53, 54, 57, 55, 56, 24, 32, 33, 35, 36, 34, 27, 28, 30, 31, 29, 37, 38, 40, 41, 39, 89, 91, 90, 61, 62, 81, 82, 72, 73, 92, 94, 93, 100, 96, 65, 66, 85, 75, 76, 101, 103, 102, 95, 63, 64, 83, 84, 74, 97, 99, 98, 58, 60, 59, 67, 69, 68, 80, 71, 86, 88, 87, 70, 77, 79, 78, 104, 106, 105, 109, 108, 107, 110]

theorem rankMapOK33_0 : checkRelabeledRanks 512 110 ranks33 symAuto33_0 rankMap33_0 = true := by
  exact Erdos23SingleEdgeRank.rankMapChecked0

end Erdos23Certificate101To102H8Core

