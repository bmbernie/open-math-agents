import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected46 :
    fastScore (degreeFourStars9.word (eligibleIndices[46]' (by decide))) < 0 := by
  decide +kernel

theorem selected47 :
    fastScore (degreeFourStars9.word (eligibleIndices[47]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
