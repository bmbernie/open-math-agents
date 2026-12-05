import Erdos23Certificate90H8CoreHalf49Data
import Erdos23Certificate90H8CoreTree49Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack49Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym49 (a b : ℕ) : halfCoeff49 a b = halfCoeff49 b a := by
  unfold halfCoeff49
  rw [treeCoeffOK49]
  rw [packCoeffOK49]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 110 vectors49 ranks49) a b

theorem halfFastOK49 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast49 B tags = fast49 B tags := by
  calc
    _ = treeFast49 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym49
    _ = _ := treeFastOK49 B tags

end Erdos23Certificate90H8Core
