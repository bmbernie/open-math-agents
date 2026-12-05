import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected50 : score (degreeFourStars9.word (indices[50]' (by decide))) < 0 := by
  change score 52647436363 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 52647436363 928097488047611872281118 = true)]
  decide +kernel

theorem selected51 : score (degreeFourStars9.word (indices[51]' (by decide))) < 0 := by
  change score 52715325515 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 52715325515 928393074838254909669918 = true)]
  decide +kernel

end DegreeFourStarShape11
