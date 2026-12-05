import Erdos23Certificate89H8CoreSlimHalf15Data
import Erdos23Certificate89H8CoreFastGram15
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq15 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf15 B tags = fastTagged15 B tags := by
  have sym : ∀ a b, indexed15 a b = indexed15 b a := by
    simp only [indexed_eq15]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 46 vectors15 ranks15
  unfold slimHalf15
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
