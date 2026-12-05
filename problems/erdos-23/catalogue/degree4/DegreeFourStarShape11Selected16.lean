import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected32 : score (degreeFourStars9.word (indices[32]' (by decide))) < 0 := by
  change score 12499173451 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12499173451 217895328471729184309790 = true)]
  decide +kernel

theorem selected33 : score (degreeFourStars9.word (indices[33]' (by decide))) < 0 := by
  change score 19403391051 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 19403391051 340347333149585704223262 = true)]
  decide +kernel

end DegreeFourStarShape11
