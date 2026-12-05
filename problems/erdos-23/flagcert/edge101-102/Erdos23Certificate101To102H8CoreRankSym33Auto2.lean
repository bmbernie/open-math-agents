import Erdos23SingleEdgeRankAction2
import Erdos23Certificate101To102H8CoreLeaf33
import FlagReplayRankGramSymmetry

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def symAuto33_2 : List (Fin 4) := [1, 0, 2, 3]
def rankMap33_2 : Array Nat := #[0, 1, 4, 5, 2, 3, 6, 7, 10, 11, 8, 9, 12, 13, 16, 17, 14, 15, 18, 19, 22, 23, 20, 21, 42, 25, 26, 43, 44, 47, 45, 46, 48, 49, 52, 50, 51, 53, 54, 57, 55, 56, 24, 27, 28, 30, 31, 29, 32, 33, 35, 36, 34, 37, 38, 40, 41, 39, 58, 60, 59, 61, 62, 65, 66, 63, 64, 67, 69, 68, 80, 71, 81, 82, 85, 83, 84, 86, 88, 87, 70, 72, 73, 75, 76, 74, 77, 79, 78, 89, 91, 90, 92, 94, 93, 100, 96, 101, 103, 102, 95, 97, 99, 98, 104, 106, 105, 109, 108, 107, 110]

theorem rankMapOK33_2 : checkRelabeledRanks 512 110 ranks33 symAuto33_2 rankMap33_2 = true := by
  exact Erdos23SingleEdgeRank.rankMapChecked2

end Erdos23Certificate101To102H8Core

