import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked1_0 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 0 32 = true := by
  decide +kernel

theorem checked1_32 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 32 32 = true := by
  decide +kernel

theorem checked1_64 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 64 32 = true := by
  decide +kernel

theorem checked1_96 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 96 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
