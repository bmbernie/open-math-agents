import TriangleFreeTenCoverageLayer7
import IndependentCoreTails7Check0000

namespace IndependentCoreTails7

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def words : List ℕ := moves.map TailMove.ordered

private theorem original_eq : moves.map TailMove.original = TriangleFreeTenCoverage.masks7.maskArray.toList := by
  rfl

private theorem checked : tailMovesValid 7 (by decide) moves = true :=
  checked0000

theorem covered : Covers 7 0 words := by
  apply covers_moved_tails (by decide) moves _ checked
  rw [original_eq]
  exact TriangleFreeTenCoverage.covered7

end IndependentCoreTails7

#print axioms IndependentCoreTails7.covered
