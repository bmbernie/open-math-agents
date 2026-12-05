import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected18 : score (degreeFourStars9.word (indices[18]' (by decide))) < 0 := by
  change score 8149811275 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8149811275 142095418801442626404894 = true)]
  decide +kernel

theorem selected19 : score (degreeFourStars9.word (indices[19]' (by decide))) < 0 := by
  change score 8150859851 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8150859851 142095997513994743513630 = true)]
  decide +kernel

end DegreeFourStarShape11
