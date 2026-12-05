import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected40 :
    fastScore (degreeFourStars9.word (eligibleIndices[40]' (by decide))) < 0 := by
  decide +kernel

theorem selected41 :
    fastScore (degreeFourStars9.word (eligibleIndices[41]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
