import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected22 : score (degreeFourStars9.word (indices[22]' (by decide))) < 0 := by
  change score 8263311435 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8263311435 142595930570332645491230 = true)]
  decide +kernel

theorem selected23 : score (degreeFourStars9.word (indices[23]' (by decide))) < 0 := by
  change score 8271708235 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8271708235 142632824342166915908126 = true)]
  decide +kernel

end DegreeFourStarShape11
