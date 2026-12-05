import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected34 : score (degreeFourStars9.word (indices[34]' (by decide))) < 0 := by
  change score 21575770187 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 21575770187 378236801100091771585054 = true)]
  decide +kernel

theorem selected35 : score (degreeFourStars9.word (indices[35]' (by decide))) < 0 := by
  change score 28127543371 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 28127543371 492055671261981525148190 = true)]
  decide +kernel

end DegreeFourStarShape11
