import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked0_128 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 128 32 = true := by
  decide +kernel

theorem checked0_160 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 160 32 = true := by
  decide +kernel

theorem checked0_192 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 192 32 = true := by
  decide +kernel

theorem checked0_224 : checkIndexWindow
    (checkRankAt transformedAuto0 transformedRank0) 224 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
