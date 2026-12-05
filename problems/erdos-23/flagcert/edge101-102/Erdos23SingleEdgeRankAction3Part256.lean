import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked3_256 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 256 32 = true := by
  decide +kernel

theorem checked3_288 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 288 32 = true := by
  decide +kernel

theorem checked3_320 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 320 32 = true := by
  decide +kernel

theorem checked3_352 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 352 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
