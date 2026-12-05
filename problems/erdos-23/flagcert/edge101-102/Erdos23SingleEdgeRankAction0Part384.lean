import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked0_384 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 384 32 = true := by
  decide +kernel

theorem checked0_416 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 416 32 = true := by
  decide +kernel

theorem checked0_448 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 448 32 = true := by
  decide +kernel

theorem checked0_480 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 480 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
