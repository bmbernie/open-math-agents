import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked2_256 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 256 32 = true := by
  decide +kernel

theorem checked2_288 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 288 32 = true := by
  decide +kernel

theorem checked2_320 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 320 32 = true := by
  decide +kernel

theorem checked2_352 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 352 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
