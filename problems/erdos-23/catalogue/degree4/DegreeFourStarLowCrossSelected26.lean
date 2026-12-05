import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected52 :
    fastScore (degreeFourStars9.word (eligibleIndices[52]' (by decide))) < 0 := by
  decide +kernel

theorem selected53 :
    fastScore (degreeFourStars9.word (eligibleIndices[53]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
