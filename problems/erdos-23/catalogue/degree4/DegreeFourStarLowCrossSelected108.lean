import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected216 :
    fastScore (degreeFourStars9.word (eligibleIndices[216]' (by decide))) < 0 := by
  decide +kernel

theorem selected217 :
    fastScore (degreeFourStars9.word (eligibleIndices[217]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
