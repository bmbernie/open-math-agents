import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected10 : score (degreeFourStars9.word (indices[10]' (by decide))) < 0 := by
  change score 4328792139 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 4328792139 75705582101637070324254 = true)]
  decide +kernel

theorem selected11 : score (degreeFourStars9.word (indices[11]' (by decide))) < 0 := by
  change score 4329062475 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 4329062475 75705726504884307755550 = true)]
  decide +kernel

end DegreeFourStarShape11
