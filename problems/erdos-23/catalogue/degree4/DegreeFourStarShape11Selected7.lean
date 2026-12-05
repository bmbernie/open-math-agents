import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected14 : score (degreeFourStars9.word (indices[14]' (by decide))) < 0 := by
  change score 8087158859 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8087158859 141818857265093767725598 = true)]
  decide +kernel

theorem selected15 : score (degreeFourStars9.word (indices[15]' (by decide))) < 0 := by
  change score 8099741771 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8099741771 141874197497314930000414 = true)]
  decide +kernel

end DegreeFourStarShape11
