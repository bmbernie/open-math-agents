import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected0 :
    fastScore (degreeFourStars9.word (eligibleIndices[0]' (by decide))) < 0 := by
  decide +kernel

theorem selected1 :
    fastScore (degreeFourStars9.word (eligibleIndices[1]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
