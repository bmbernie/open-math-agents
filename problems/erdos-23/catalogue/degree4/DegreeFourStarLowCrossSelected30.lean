import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected60 :
    fastScore (degreeFourStars9.word (eligibleIndices[60]' (by decide))) < 0 := by
  decide +kernel

theorem selected61 :
    fastScore (degreeFourStars9.word (eligibleIndices[61]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
