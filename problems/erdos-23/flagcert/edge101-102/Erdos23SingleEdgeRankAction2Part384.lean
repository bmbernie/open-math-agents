import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked2_384 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 384 32 = true := by
  decide +kernel

theorem checked2_416 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 416 32 = true := by
  decide +kernel

theorem checked2_448 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 448 32 = true := by
  decide +kernel

theorem checked2_480 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 480 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
