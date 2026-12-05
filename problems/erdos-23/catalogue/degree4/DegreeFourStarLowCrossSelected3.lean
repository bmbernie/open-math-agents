import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected6 :
    fastScore (degreeFourStars9.word (eligibleIndices[6]' (by decide))) < 0 := by
  decide +kernel

theorem selected7 :
    fastScore (degreeFourStars9.word (eligibleIndices[7]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
