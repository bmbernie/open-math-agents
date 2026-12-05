import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected16 : score (degreeFourStars9.word (indices[16]' (by decide))) < 0 := by
  change score 8108122187 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8108122187 141911090701809790419486 = true)]
  decide +kernel

theorem selected17 : score (degreeFourStars9.word (indices[17]' (by decide))) < 0 := by
  change score 8109170763 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8109170763 141911669414361907528222 = true)]
  decide +kernel

end DegreeFourStarShape11
