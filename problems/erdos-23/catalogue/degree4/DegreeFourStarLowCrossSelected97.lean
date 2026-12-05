import DegreeFourStarLowCrossFusedEvaluator

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected194 :
    fastScore (degreeFourStars9.word (eligibleIndices[194]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

theorem selected195 :
    fastScore (degreeFourStars9.word (eligibleIndices[195]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

end DegreeFourStarLowCross
