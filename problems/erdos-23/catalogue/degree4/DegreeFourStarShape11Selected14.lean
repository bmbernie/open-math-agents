import DegreeFourStarShape11Data

namespace DegreeFourStarShape11
open Erdos23Enumeration DegreeFourStarHostCoverage

set_option maxHeartbeats 0
set_option maxRecDepth 30000

theorem selected28 : score (degreeFourStars9.word (indices[28]' (by decide))) < 0 := by
  change score 12365086795 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12365086795 217302798875963876049438 = true)]
  decide +kernel

theorem selected29 : score (degreeFourStars9.word (indices[29]' (by decide))) < 0 := by
  change score 12433113163 < 0
  rw [← scorePadded_eq (by decide +kernel : checkPaddedMatrix 9 12433113163 217598457939692362269214 = true)]
  decide +kernel

end DegreeFourStarShape11
