import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked0_256 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 256 32 = true := by
  decide +kernel

theorem checked0_288 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 288 32 = true := by
  decide +kernel

theorem checked0_320 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 320 32 = true := by
  decide +kernel

theorem checked0_352 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 352 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
