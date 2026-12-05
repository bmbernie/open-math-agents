import Erdos23Certificate89H8CoreSlimHalf21Data
import Erdos23Certificate89H8CoreFastGram21
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq21 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf21 B tags = fastTagged21 B tags := by
  have sym : ∀ a b, indexed21 a b = indexed21 b a := by
    simp only [indexed_eq21]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 57 vectors21 ranks21
  unfold slimHalf21
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
