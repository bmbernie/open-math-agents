import Erdos23Certificate89H8CoreSlimHalf30Data
import Erdos23Certificate89H8CoreFastGram30
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq30 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf30 B tags = fastTagged30 B tags := by
  have sym : ∀ a b, indexed30 a b = indexed30 b a := by
    simp only [indexed_eq30]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 110 vectors30 ranks30
  unfold slimHalf30
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
