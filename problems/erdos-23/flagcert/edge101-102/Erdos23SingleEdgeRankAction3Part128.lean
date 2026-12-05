import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked3_128 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 128 32 = true := by
  decide +kernel

theorem checked3_160 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 160 32 = true := by
  decide +kernel

theorem checked3_192 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 192 32 = true := by
  decide +kernel

theorem checked3_224 : checkIndexWindow
    (checkRankAt transformedAuto3 transformedRank3) 224 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
