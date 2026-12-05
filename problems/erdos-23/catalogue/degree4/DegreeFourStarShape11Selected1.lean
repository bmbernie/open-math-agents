import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected2 : score (degreeFourStars9.word (indices[2]' (by decide))) < 0 := by
  change score 3766755403 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3766755403 66150168645101704053278 = true)]
  decide +kernel

theorem selected3 : score (degreeFourStars9.word (indices[3]' (by decide))) < 0 := by
  change score 3775006795 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3775006795 66186989864553130902046 = true)]
  decide +kernel

end DegreeFourStarShape11
