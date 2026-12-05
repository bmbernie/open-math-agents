import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected58 : score (degreeFourStars9.word (indices[58]' (by decide))) < 0 := by
  change score 61237370955 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 61237370955 1079213224506639773860382 = true)]
  decide +kernel

theorem selected59 : score (degreeFourStars9.word (indices[59]' (by decide))) < 0 := by
  change score 62311120971 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 62311120971 1098102690721822352343582 = true)]
  decide +kernel

end DegreeFourStarShape11
