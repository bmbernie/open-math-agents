import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected26 : score (degreeFourStars9.word (indices[26]' (by decide))) < 0 := by
  change score 12353421387 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12353421387 217247965298675073614366 = true)]
  decide +kernel

theorem selected27 : score (degreeFourStars9.word (indices[27]' (by decide))) < 0 := by
  change score 12364955723 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12364955723 217302726818361264964126 = true)]
  decide +kernel

end DegreeFourStarShape11
