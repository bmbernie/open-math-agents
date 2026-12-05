import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected12 :
    fastScore (degreeFourStars9.word (eligibleIndices[12]' (by decide))) < 0 := by
  decide +kernel

theorem selected13 :
    fastScore (degreeFourStars9.word (eligibleIndices[13]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
