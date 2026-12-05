import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected56 :
    fastScore (degreeFourStars9.word (eligibleIndices[56]' (by decide))) < 0 := by
  decide +kernel

theorem selected57 :
    fastScore (degreeFourStars9.word (eligibleIndices[57]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
