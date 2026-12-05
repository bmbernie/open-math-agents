import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected22 :
    fastScore (degreeFourStars9.word (eligibleIndices[22]' (by decide))) < 0 := by
  decide +kernel

theorem selected23 :
    fastScore (degreeFourStars9.word (eligibleIndices[23]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
