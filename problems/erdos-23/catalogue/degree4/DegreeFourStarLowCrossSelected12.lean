import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected24 :
    fastScore (degreeFourStars9.word (eligibleIndices[24]' (by decide))) < 0 := by
  decide +kernel

theorem selected25 :
    fastScore (degreeFourStars9.word (eligibleIndices[25]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
