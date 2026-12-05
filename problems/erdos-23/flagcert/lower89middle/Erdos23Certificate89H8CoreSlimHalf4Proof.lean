import Erdos23Certificate89H8CoreSlimHalf4Data
import Erdos23Certificate89H8CoreFastGram4
import FlagReplayGramHalfProof

namespace Erdos23Certificate89H8Core
open Erd23Core
set_option maxHeartbeats 0
set_option maxRecDepth 21000

theorem slimHalf_eq4 (B : Matrix 8) (tags : List (RootTag 8)) :
    slimHalf4 B tags = fastTagged4 B tags := by
  have sym : ∀ a b, treeCoeff4 a b = treeCoeff4 b a := by
    rw [treeCoeffOK4, packedCoef4_ok]
    exact Erdos23Enumeration.core_denseCoeff_symm 512 177 vectors4 ranks4
  unfold slimHalf4
  rw [Erdos23Enumeration.core_halfOrbitGramRoots _ _ _ _ _ (Erdos23Enumeration.core_orbitCoeff_symm _ _ sym)] <;> rfl

end Erdos23Certificate89H8Core
