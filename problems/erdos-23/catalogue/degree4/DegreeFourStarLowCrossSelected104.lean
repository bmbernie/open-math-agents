import DegreeFourStarLowCrossFusedEvaluator

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected208 :
    fastScore (degreeFourStars9.word (eligibleIndices[208]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

theorem selected209 :
    fastScore (degreeFourStars9.word (eligibleIndices[209]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

end DegreeFourStarLowCross
