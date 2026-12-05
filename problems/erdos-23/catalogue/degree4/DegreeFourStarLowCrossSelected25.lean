import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected50 :
    fastScore (degreeFourStars9.word (eligibleIndices[50]' (by decide))) < 0 := by
  decide +kernel

theorem selected51 :
    fastScore (degreeFourStars9.word (eligibleIndices[51]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
