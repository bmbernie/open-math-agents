import DegreeFourStarComplementHostsBase

namespace DegreeFourStarComplementHosts
open Erdos23Enumeration Erdos23Catalogue.DegreeFourStarCoverage DegreeFourStarHostCoverage

set_option maxRecDepth 30000
set_option maxHeartbeats 0

private theorem covered : checkWindow 0 676 = true := by decide +kernel

theorem index_selected {i : ℕ} (bound : i < degreeFourStars9.count)
    (allowed : ComplementaryProfilesAdjacent (matrix 9 (degreeFourStars9.word i)) 0) :
    ∃ j, j < 503 ∧ hostIndex j = i := by
  apply index_selected_of_check _ allowed
  exact checkAt_of_window covered ⟨Nat.zero_le _, bound⟩

end DegreeFourStarComplementHosts
