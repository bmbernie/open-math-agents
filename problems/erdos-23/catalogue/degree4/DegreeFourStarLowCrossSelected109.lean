import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected218 :
    fastScore (degreeFourStars9.word (eligibleIndices[218]' (by decide))) < 0 := by
  decide +kernel

theorem selected219 :
    fastScore (degreeFourStars9.word (eligibleIndices[219]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
