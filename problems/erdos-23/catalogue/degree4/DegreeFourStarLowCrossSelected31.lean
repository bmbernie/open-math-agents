import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected62 :
    fastScore (degreeFourStars9.word (eligibleIndices[62]' (by decide))) < 0 := by
  decide +kernel

theorem selected63 :
    fastScore (degreeFourStars9.word (eligibleIndices[63]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
