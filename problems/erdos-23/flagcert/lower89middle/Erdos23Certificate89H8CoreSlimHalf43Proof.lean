import Erdos23Certificate89H8CoreSlimHalf43Data
import Erdos23Certificate89H8CoreFastGram43
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq43 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf43 B tags = fastTagged43 B tags := by
  have sym : ∀ a b, indexed43 a b = indexed43 b a := by
    simp only [indexed_eq43]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 81 vectors43 ranks43
  unfold slimHalf43
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
