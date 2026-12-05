import Erdos23Certificate89H8CoreSlimHalf1Data
import Erdos23Certificate89H8CoreFastGram1
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq1 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf1 B tags = fastTagged1 B tags := by
  have sym : ∀ a b, indexed1 a b = indexed1 b a := by
    simp only [indexed_eq1]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 70 vectors1 ranks1
  unfold slimHalf1
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
