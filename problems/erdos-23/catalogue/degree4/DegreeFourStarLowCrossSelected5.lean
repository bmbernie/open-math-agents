import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected10 :
    fastScore (degreeFourStars9.word (eligibleIndices[10]' (by decide))) < 0 := by
  decide +kernel

theorem selected11 :
    fastScore (degreeFourStars9.word (eligibleIndices[11]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
