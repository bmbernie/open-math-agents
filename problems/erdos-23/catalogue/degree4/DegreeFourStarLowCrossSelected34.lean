import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected68 :
    fastScore (degreeFourStars9.word (eligibleIndices[68]' (by decide))) < 0 := by
  decide +kernel

theorem selected69 :
    fastScore (degreeFourStars9.word (eligibleIndices[69]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
