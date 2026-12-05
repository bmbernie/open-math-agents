import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected56 : score (degreeFourStars9.word (indices[56]' (by decide))) < 0 := by
  change score 55851499595 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 55851499595 984691882981055543902750 = true)]
  decide +kernel

theorem selected57 : score (degreeFourStars9.word (indices[57]' (by decide))) < 0 := by
  change score 60700233803 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 60700233803 1069768347280581109088798 = true)]
  decide +kernel

end DegreeFourStarShape11
