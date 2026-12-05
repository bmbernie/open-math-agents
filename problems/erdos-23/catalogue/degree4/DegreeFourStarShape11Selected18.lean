import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected36 : score (degreeFourStars9.word (indices[36]' (by decide))) < 0 := by
  change score 29532635211 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 29532635211 519483669352978821087774 = true)]
  decide +kernel

theorem selected37 : score (degreeFourStars9.word (indices[37]' (by decide))) < 0 := by
  change score 29599744075 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 29599744075 519778821761757801284126 = true)]
  decide +kernel

end DegreeFourStarShape11
