import TriangleFreeTenCoverageLayer9
import IndependentCoreTails9Check0000
import IndependentCoreTails9Check0128
import IndependentCoreTails9Check0256
import IndependentCoreTails9Check0384
import IndependentCoreTails9Check0512
import IndependentCoreTails9Check0640
import IndependentCoreTails9Check0768
import IndependentCoreTails9Check0896
import IndependentCoreTails9Check1024
import IndependentCoreTails9Check1152
import IndependentCoreTails9Check1280
import IndependentCoreTails9Check1408
import IndependentCoreTails9Check1536
import IndependentCoreTails9Check1664
import IndependentCoreTails9Check1792

namespace IndependentCoreTails9

open Erdos23Enumeration Erdos23Enumeration.IndependentCoreLayout

set_option maxRecDepth 12000
set_option maxHeartbeats 1000000

def words : List ℕ := moves.map TailMove.ordered

private theorem original_eq : moves.map TailMove.original = TriangleFreeTenCoverage.masks9.maskArray.toList := by
  rfl

private theorem checked : tailMovesValid 9 (by decide) moves = true :=
  tailMovesValid_append 9 (by decide) _ _ checked0000 <|
  tailMovesValid_append 9 (by decide) _ _ checked0128 <|
  tailMovesValid_append 9 (by decide) _ _ checked0256 <|
  tailMovesValid_append 9 (by decide) _ _ checked0384 <|
  tailMovesValid_append 9 (by decide) _ _ checked0512 <|
  tailMovesValid_append 9 (by decide) _ _ checked0640 <|
  tailMovesValid_append 9 (by decide) _ _ checked0768 <|
  tailMovesValid_append 9 (by decide) _ _ checked0896 <|
  tailMovesValid_append 9 (by decide) _ _ checked1024 <|
  tailMovesValid_append 9 (by decide) _ _ checked1152 <|
  tailMovesValid_append 9 (by decide) _ _ checked1280 <|
  tailMovesValid_append 9 (by decide) _ _ checked1408 <|
  tailMovesValid_append 9 (by decide) _ _ checked1536 <|
  tailMovesValid_append 9 (by decide) _ _ checked1664 <|
  checked1792

theorem covered : Covers 9 0 words := by
  apply covers_moved_tails (by decide) moves _ checked
  rw [original_eq]
  exact TriangleFreeTenCoverage.covered9

end IndependentCoreTails9

#print axioms IndependentCoreTails9.covered
