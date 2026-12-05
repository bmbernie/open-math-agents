import DegreeFourStarLowCrossFusedEvaluator

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected174 :
    fastScore (degreeFourStars9.word (eligibleIndices[174]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

theorem selected175 :
    fastScore (degreeFourStars9.word (eligibleIndices[175]' (by decide))) < 0 := by
  rw [← DegreeFourStarLowCrossFused.packedScore_eq]
  decide +kernel

end DegreeFourStarLowCross
