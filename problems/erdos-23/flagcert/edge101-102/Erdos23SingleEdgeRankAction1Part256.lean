import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked1_256 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 256 32 = true := by
  decide +kernel

theorem checked1_288 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 288 32 = true := by
  decide +kernel

theorem checked1_320 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 320 32 = true := by
  decide +kernel

theorem checked1_352 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 352 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
