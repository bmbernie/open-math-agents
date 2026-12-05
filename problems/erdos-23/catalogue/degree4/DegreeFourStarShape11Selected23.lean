import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected46 : score (degreeFourStars9.word (indices[46]' (by decide))) < 0 := by
  change score 44191465547 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 44191465547 777569615734424144708126 = true)]
  decide +kernel

theorem selected47 : score (degreeFourStars9.word (indices[47]' (by decide))) < 0 := by
  change score 47396167755 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 47396167755 834164370397286082282014 = true)]
  decide +kernel

end DegreeFourStarShape11
