import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected220 :
    fastScore (degreeFourStars9.word (eligibleIndices[220]' (by decide))) < 0 := by
  decide +kernel

theorem selected221 :
    fastScore (degreeFourStars9.word (eligibleIndices[221]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
