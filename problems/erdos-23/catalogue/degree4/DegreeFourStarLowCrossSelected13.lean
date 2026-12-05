import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected26 :
    fastScore (degreeFourStars9.word (eligibleIndices[26]' (by decide))) < 0 := by
  decide +kernel

theorem selected27 :
    fastScore (degreeFourStars9.word (eligibleIndices[27]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
