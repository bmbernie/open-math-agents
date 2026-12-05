import DegreeFourStarLowCrossEligible

namespace DegreeFourStarLowCross
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected224 :
    fastScore (degreeFourStars9.word (eligibleIndices[224]' (by decide))) < 0 := by
  decide +kernel

theorem selected225 :
    fastScore (degreeFourStars9.word (eligibleIndices[225]' (by decide))) < 0 := by
  decide +kernel

end DegreeFourStarLowCross
