import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked0_0 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 0 32 = true := by
  decide +kernel

theorem checked0_32 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 32 32 = true := by
  decide +kernel

theorem checked0_64 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 64 32 = true := by
  decide +kernel

theorem checked0_96 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 96 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
