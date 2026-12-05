import DegreeFourStarLowCrossFusedEvaluator

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected118 :
    fastScore (degreeFourStars9.word (eligibleIndices[118]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

theorem selected119 :
    fastScore (degreeFourStars9.word (eligibleIndices[119]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

end DegreeFourStarLowCross
