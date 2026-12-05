import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected8 : score (degreeFourStars9.word (indices[8]' (by decide))) < 0 := by
  change score 3968081995 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3968081995 67037922707248603595294 = true)]
  decide +kernel

theorem selected9 : score (degreeFourStars9.word (indices[9]' (by decide))) < 0 := by
  change score 4311877707 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 4311877707 75631722847850180395550 = true)]
  decide +kernel

end DegreeFourStarShape11
