import DegreeFourStarLowCrossFusedEvaluator

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected162 :
    fastScore (degreeFourStars9.word (eligibleIndices[162]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

theorem selected163 :
    fastScore (degreeFourStars9.word (eligibleIndices[163]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

end DegreeFourStarLowCross
