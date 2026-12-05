import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected12 : score (degreeFourStars9.word (indices[12]' (by decide))) < 0 := by
  change score 8070381643 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8070381643 141745070280020016366110 = true)]
  decide +kernel

theorem selected13 : score (degreeFourStars9.word (indices[13]' (by decide))) < 0 := by
  change score 8086884427 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8086884427 141818712721104755360286 = true)]
  decide +kernel

end DegreeFourStarShape11
