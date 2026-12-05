import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected42 :
    fastScore (degreeFourStars9.word (eligibleIndices[42]' (by decide))) < 0 := by
  decide +kernel

theorem selected43 :
    fastScore (degreeFourStars9.word (eligibleIndices[43]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
