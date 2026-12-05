import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected44 :
    fastScore (degreeFourStars9.word (eligibleIndices[44]' (by decide))) < 0 := by
  decide +kernel

theorem selected45 :
    fastScore (degreeFourStars9.word (eligibleIndices[45]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
