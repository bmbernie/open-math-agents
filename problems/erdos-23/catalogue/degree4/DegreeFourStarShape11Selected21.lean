import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected42 : score (degreeFourStars9.word (indices[42]' (by decide))) < 0 := by
  change score 36541317195 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 36541317195 644750887673118729699870 = true)]
  decide +kernel

theorem selected43 : score (degreeFourStars9.word (indices[43]' (by decide))) < 0 := by
  change score 38671616075 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 38671616075 682455815896599590355486 = true)]
  decide +kernel

end DegreeFourStarShape11
