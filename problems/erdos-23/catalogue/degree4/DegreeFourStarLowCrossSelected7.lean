import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected14 :
    fastScore (degreeFourStars9.word (eligibleIndices[14]' (by decide))) < 0 := by
  decide +kernel

theorem selected15 :
    fastScore (degreeFourStars9.word (eligibleIndices[15]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
