import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected8 :
    fastScore (degreeFourStars9.word (eligibleIndices[8]' (by decide))) < 0 := by
  decide +kernel

theorem selected9 :
    fastScore (degreeFourStars9.word (eligibleIndices[9]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
