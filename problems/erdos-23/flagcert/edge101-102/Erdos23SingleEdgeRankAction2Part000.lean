import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked2_0 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 0 32 = true := by
  decide +kernel

theorem checked2_32 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 32 32 = true := by
  decide +kernel

theorem checked2_64 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 64 32 = true := by
  decide +kernel

theorem checked2_96 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 96 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
