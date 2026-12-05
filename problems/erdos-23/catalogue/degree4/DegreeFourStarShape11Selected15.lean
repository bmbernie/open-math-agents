import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected30 : score (degreeFourStars9.word (indices[30]' (by decide))) < 0 := by
  change score 12433244235 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12433244235 217598529997294973354526 = true)]
  decide +kernel

theorem selected31 : score (degreeFourStars9.word (indices[31]' (by decide))) < 0 := by
  change score 12487639115 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12487639115 217840566952042992960030 = true)]
  decide +kernel

end DegreeFourStarShape11
