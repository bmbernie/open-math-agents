import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected66 :
    fastScore (degreeFourStars9.word (eligibleIndices[66]' (by decide))) < 0 := by
  decide +kernel

theorem selected67 :
    fastScore (degreeFourStars9.word (eligibleIndices[67]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
