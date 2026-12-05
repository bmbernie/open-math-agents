import Erdos23Certificate89H8CoreSlimHalf31Data
import Erdos23Certificate89H8CoreFastGram31
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq31 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf31 B tags = fastTagged31 B tags := by
  have sym : ∀ a b, indexed31 a b = indexed31 b a := by
    simp only [indexed_eq31]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 67 vectors31 ranks31
  unfold slimHalf31
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
