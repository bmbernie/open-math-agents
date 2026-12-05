import Erdos23SingleEdgeRankAction1
import Erdos23Certificate101To102H8CoreLeaf33
import FlagReplayRankGramSymmetry

namespace Erdos23Certificate101To102H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erd23Core

def symAuto33_1 : List (Fin 4) := [0, 1, 3, 2]
def rankMap33_1 : Array Nat := #[0, 1, 2, 3, 4, 5, 12, 13, 14, 15, 16, 17, 6, 7, 8, 9, 10, 11, 18, 19, 20, 21, 22, 23, 24, 25, 26, 32, 33, 34, 35, 36, 27, 28, 29, 30, 31, 37, 38, 39, 40, 41, 42, 48, 49, 50, 51, 52, 43, 44, 45, 46, 47, 53, 54, 55, 56, 57, 89, 90, 91, 61, 62, 72, 73, 81, 82, 92, 93, 94, 95, 96, 63, 64, 74, 83, 84, 97, 98, 99, 100, 65, 66, 75, 76, 85, 101, 102, 103, 58, 59, 60, 67, 68, 69, 70, 71, 77, 78, 79, 80, 86, 87, 88, 104, 105, 106, 107, 108, 109, 110]

theorem rankMapOK33_1 : checkRelabeledRanks 512 110 ranks33 symAuto33_1 rankMap33_1 = true := by
  exact Erdos23SingleEdgeRank.rankMapChecked1

end Erdos23Certificate101To102H8Core

