import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected40 : score (degreeFourStars9.word (indices[40]' (by decide))) < 0 := by
  change score 35467313227 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 35467313227 625861277622028323783198 = true)]
  decide +kernel

theorem selected41 : score (degreeFourStars9.word (indices[41]' (by decide))) < 0 := by
  change score 36516151371 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 36516151371 644640207199880412922398 = true)]
  decide +kernel

end DegreeFourStarShape11
