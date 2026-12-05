import Erdos23SingleEdgeRankData
import CheckedCodeRanks

namespace Erdos23SingleEdgeRank
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

open Erdos23Enumeration

theorem checked2_128 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 128 32 = true := by
  decide +kernel

theorem checked2_160 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 160 32 = true := by
  decide +kernel

theorem checked2_192 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 192 32 = true := by
  decide +kernel

theorem checked2_224 : checkIndexWindow
    (checkRankAt transformedAuto2 transformedRank2) 224 32 = true := by
  decide +kernel

end Erdos23SingleEdgeRank
