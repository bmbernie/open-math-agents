import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected60 : score (degreeFourStars9.word (indices[60]' (by decide))) < 0 := by
  change score 63921733707 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 63921733707 1126436889619040290865694 = true)]
  decide +kernel

end DegreeFourStarShape11
