import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected16 :
    fastScore (degreeFourStars9.word (eligibleIndices[16]' (by decide))) < 0 := by
  decide +kernel

theorem selected17 :
    fastScore (degreeFourStars9.word (eligibleIndices[17]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
