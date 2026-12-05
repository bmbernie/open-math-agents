import Erdos23Certificate90H8CoreHalf50Data
import Erdos23Certificate90H8CoreTree50Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack50Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym50 (a b : ℕ) : halfCoeff50 a b = halfCoeff50 b a := by
  unfold halfCoeff50
  rw [treeCoeffOK50]
  rw [packCoeffOK50]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 57 vectors50 ranks50) a b

theorem halfFastOK50 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast50 B tags = fast50 B tags := by
  calc
    _ = treeFast50 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym50
    _ = _ := treeFastOK50 B tags

end Erdos23Certificate90H8Core
