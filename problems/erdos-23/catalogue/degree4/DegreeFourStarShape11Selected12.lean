import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected24 : score (degreeFourStars9.word (indices[24]' (by decide))) < 0 := by
  change score 8284291147 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8284291147 142688164574388078182942 = true)]
  decide +kernel

theorem selected25 : score (degreeFourStars9.word (indices[25]' (by decide))) < 0 := by
  change score 12353355851 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12353355851 217247929269878037905950 = true)]
  decide +kernel

end DegreeFourStarShape11
