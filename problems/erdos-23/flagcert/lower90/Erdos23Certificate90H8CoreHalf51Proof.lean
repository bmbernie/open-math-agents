import Erdos23Certificate90H8CoreHalf51Data
import Erdos23Certificate90H8CoreTree51Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack51Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym51 (a b : ℕ) : halfCoeff51 a b = halfCoeff51 b a := by
  unfold halfCoeff51
  rw [treeCoeffOK51]
  rw [packCoeffOK51]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 177 vectors51 ranks51) a b

theorem halfFastOK51 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast51 B tags = fast51 B tags := by
  calc
    _ = treeFast51 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym51
    _ = _ := treeFastOK51 B tags

end Erdos23Certificate90H8Core
