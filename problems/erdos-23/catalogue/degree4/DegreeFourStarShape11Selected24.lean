import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected48 : score (degreeFourStars9.word (indices[48]' (by decide))) < 0 := by
  change score 52110299211 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 52110299211 918652610821553207509534 = true)]
  decide +kernel

theorem selected49 : score (degreeFourStars9.word (indices[49]' (by decide))) < 0 := by
  change score 52647182411 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 52647182411 928097344211704044847646 = true)]
  decide +kernel

end DegreeFourStarShape11
