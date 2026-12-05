import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected0 : score (degreeFourStars9.word (indices[0]' (by decide))) < 0 := by
  change score 2156413003 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 2156413003 37816114151131002962462 = true)]
  decide +kernel

theorem selected1 : score (degreeFourStars9.word (indices[1]' (by decide))) < 0 := by
  change score 2181578827 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 2181578827 37926794624369319739934 = true)]
  decide +kernel

end DegreeFourStarShape11
