import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected34 :
    fastScore (degreeFourStars9.word (eligibleIndices[34]' (by decide))) < 0 := by
  decide +kernel

theorem selected35 :
    fastScore (degreeFourStars9.word (eligibleIndices[35]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
