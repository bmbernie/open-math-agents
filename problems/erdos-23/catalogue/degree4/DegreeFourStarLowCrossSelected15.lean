import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected30 :
    fastScore (degreeFourStars9.word (eligibleIndices[30]' (by decide))) < 0 := by
  decide +kernel

theorem selected31 :
    fastScore (degreeFourStars9.word (eligibleIndices[31]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
