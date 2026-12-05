import DegreeFourStarLowCrossEligible
import DegreeFourStarLowCrossFusedData

namespace DegreeFourStarLowCrossFused
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage

def packedScore (word : ℕ) : ℤ := evalCheckedGroups groups (packedMatrix 9 word)

theorem packedScore_eq (word : ℕ) : packedScore word = DegreeFourStarLowCross.fastScore word := by
  rw [DegreeFourStarLowCross.fastScore_eq, ← score_eq]
  simp [packedScore, packedMatrix_eq, score]

end DegreeFourStarLowCrossFused
