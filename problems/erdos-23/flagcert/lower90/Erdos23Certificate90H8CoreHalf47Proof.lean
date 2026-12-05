import Erdos23Certificate90H8CoreHalf47Data
import Erdos23Certificate90H8CoreTree47Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack47Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym47 (a b : ℕ) : halfCoeff47 a b = halfCoeff47 b a := by
  unfold halfCoeff47
  rw [treeCoeffOK47]
  rw [packCoeffOK47]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 67 vectors47 ranks47) a b

theorem halfFastOK47 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast47 B tags = fast47 B tags := by
  calc
    _ = treeFast47 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym47
    _ = _ := treeFastOK47 B tags

end Erdos23Certificate90H8Core
