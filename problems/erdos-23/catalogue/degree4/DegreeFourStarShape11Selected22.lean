import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected44 : score (degreeFourStars9.word (indices[44]' (by decide))) < 0 := by
  change score 38672015435 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 38672015435 682456032284890261357086 = true)]
  decide +kernel

theorem selected45 : score (degreeFourStars9.word (indices[45]' (by decide))) < 0 := by
  change score 38672664651 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 38672664651 682456394609151707464222 = true)]
  decide +kernel

end DegreeFourStarShape11
