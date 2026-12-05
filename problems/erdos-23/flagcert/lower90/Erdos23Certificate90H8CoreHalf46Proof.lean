import Erdos23Certificate90H8CoreHalf46Data
import Erdos23Certificate90H8CoreTree46Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack46Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym46 (a b : ℕ) : halfCoeff46 a b = halfCoeff46 b a := by
  unfold halfCoeff46
  rw [treeCoeffOK46]
  rw [packCoeffOK46]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 81 vectors46 ranks46) a b

theorem halfFastOK46 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast46 B tags = fast46 B tags := by
  calc
    _ = treeFast46 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym46
    _ = _ := treeFastOK46 B tags

end Erdos23Certificate90H8Core
