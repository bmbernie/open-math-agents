import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected38 : score (degreeFourStars9.word (indices[38]' (by decide))) < 0 := by
  change score 29733961803 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 29733961803 520371423415125720629790 = true)]
  decide +kernel

theorem selected39 : score (degreeFourStars9.word (indices[39]' (by decide))) < 0 := by
  change score 30299922507 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 30299922507 529945139212487592509982 = true)]
  decide +kernel

end DegreeFourStarShape11
