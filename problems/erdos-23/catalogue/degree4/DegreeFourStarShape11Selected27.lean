import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected54 : score (degreeFourStars9.word (indices[54]' (by decide))) < 0 := by
  change score 53763129419 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 53763129419 947171426198335114183198 = true)]
  decide +kernel

theorem selected55 : score (degreeFourStars9.word (indices[55]' (by decide))) < 0 := by
  change score 53787887691 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 53787887691 947281889999613054960158 = true)]
  decide +kernel

end DegreeFourStarShape11
