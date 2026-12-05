import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected70 :
    fastScore (degreeFourStars9.word (eligibleIndices[70]' (by decide))) < 0 := by
  decide +kernel

theorem selected71 :
    fastScore (degreeFourStars9.word (eligibleIndices[71]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
