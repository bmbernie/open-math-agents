import Erdos23Certificate90H8CoreHalf38Data
import Erdos23Certificate90H8CoreTree38Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack38Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym38 (a b : ℕ) : halfCoeff38 a b = halfCoeff38 b a := by
  unfold halfCoeff38
  rw [treeCoeffOK38]
  rw [packCoeffOK38]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 46 vectors38 ranks38) a b

theorem halfFastOK38 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast38 B tags = fast38 B tags := by
  calc
    _ = treeFast38 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym38
    _ = _ := treeFastOK38 B tags

end Erdos23Certificate90H8Core
