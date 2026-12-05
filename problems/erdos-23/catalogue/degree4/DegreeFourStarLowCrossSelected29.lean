import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected58 :
    fastScore (degreeFourStars9.word (eligibleIndices[58]' (by decide))) < 0 := by
  decide +kernel

theorem selected59 :
    fastScore (degreeFourStars9.word (eligibleIndices[59]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
