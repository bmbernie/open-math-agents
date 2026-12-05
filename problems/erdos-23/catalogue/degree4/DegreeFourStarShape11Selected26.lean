import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected52 : score (degreeFourStars9.word (indices[52]' (by decide))) < 0 := by
  change score 53721178187 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 53721178187 946986953979124745765406 = true)]
  decide +kernel

theorem selected53 : score (degreeFourStars9.word (indices[53]' (by decide))) < 0 := by
  change score 53721186379 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 53721186379 946986954262794450764318 = true)]
  decide +kernel

end DegreeFourStarShape11
