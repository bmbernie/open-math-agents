import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected6 : score (degreeFourStars9.word (indices[6]' (by decide))) < 0 := by
  change score 3909224523 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3909224523 66779591517921050247710 = true)]
  decide +kernel

theorem selected7 : score (degreeFourStars9.word (indices[7]' (by decide))) < 0 := by
  change score 3963883595 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 3963883595 67019475822433085620766 = true)]
  decide +kernel

end DegreeFourStarShape11
