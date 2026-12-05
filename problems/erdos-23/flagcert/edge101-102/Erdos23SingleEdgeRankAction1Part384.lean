import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked1_384 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 384 32 = true := by
  decide +kernel

theorem checked1_416 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 416 32 = true := by
  decide +kernel

theorem checked1_448 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 448 32 = true := by
  decide +kernel

theorem checked1_480 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 480 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
