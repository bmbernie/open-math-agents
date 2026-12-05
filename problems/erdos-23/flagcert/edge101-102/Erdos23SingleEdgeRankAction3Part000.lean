import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked3_0 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 0 32 = true := by
  decide +kernel

theorem checked3_32 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 32 32 = true := by
  decide +kernel

theorem checked3_64 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 64 32 = true := by
  decide +kernel

theorem checked3_96 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 96 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
