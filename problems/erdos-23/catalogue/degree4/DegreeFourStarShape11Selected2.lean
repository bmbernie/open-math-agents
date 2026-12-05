import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected4 : score (degreeFourStars9.word (indices[4]' (by decide))) < 0 := by
  change score 3775144011 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3775144011 66187062133266269471262 = true)]
  decide +kernel

theorem selected5 : score (degreeFourStars9.word (indices[5]' (by decide))) < 0 := by
  change score 3900973131 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3900973131 66742770298469623398942 = true)]
  decide +kernel

end DegreeFourStarShape11
