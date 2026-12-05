import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected36 :
    fastScore (degreeFourStars9.word (eligibleIndices[36]' (by decide))) < 0 := by
  decide +kernel

theorem selected37 :
    fastScore (degreeFourStars9.word (eligibleIndices[37]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
