import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected38 :
    fastScore (degreeFourStars9.word (eligibleIndices[38]' (by decide))) < 0 := by
  decide +kernel

theorem selected39 :
    fastScore (degreeFourStars9.word (eligibleIndices[39]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
