import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected20 : score (degreeFourStars9.word (indices[20]' (by decide))) < 0 := by
  change score 8204599371 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8204599371 142337671933387935711774 = true)]
  decide +kernel

theorem selected21 : score (degreeFourStars9.word (indices[21]' (by decide))) < 0 := by
  change score 8221102155 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 8221102155 142411314374472674705950 = true)]
  decide +kernel

end DegreeFourStarShape11
