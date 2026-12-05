import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked1_128 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 128 32 = true := by
  decide +kernel

theorem checked1_160 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 160 32 = true := by
  decide +kernel

theorem checked1_192 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 192 32 = true := by
  decide +kernel

theorem checked1_224 : checkIndexWindow
    (checkRankAt transformedAuto1 transformedRank1) 224 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
