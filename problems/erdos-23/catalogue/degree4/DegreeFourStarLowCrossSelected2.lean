import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected4 :
    fastScore (degreeFourStars9.word (eligibleIndices[4]' (by decide))) < 0 := by
  decide +kernel

theorem selected5 :
    fastScore (degreeFourStars9.word (eligibleIndices[5]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
