import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected222 :
    fastScore (degreeFourStars9.word (eligibleIndices[222]' (by decide))) < 0 := by
  decide +kernel

theorem selected223 :
    fastScore (degreeFourStars9.word (eligibleIndices[223]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
