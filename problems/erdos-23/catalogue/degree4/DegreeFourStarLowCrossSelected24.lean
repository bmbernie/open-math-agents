import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected48 :
    fastScore (degreeFourStars9.word (eligibleIndices[48]' (by decide))) < 0 := by
  decide +kernel

theorem selected49 :
    fastScore (degreeFourStars9.word (eligibleIndices[49]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
