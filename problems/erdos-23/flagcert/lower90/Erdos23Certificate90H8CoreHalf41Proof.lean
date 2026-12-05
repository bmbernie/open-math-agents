import Erdos23Certificate90H8CoreHalf41Data
import Erdos23Certificate90H8CoreTree41Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack41Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym41 (a b : ℕ) : halfCoeff41 a b = halfCoeff41 b a := by
  unfold halfCoeff41
  rw [treeCoeffOK41]
  rw [packCoeffOK41]
  exact core_orbitCoeff_symm _ _ (core_denseCoeff_symm 512 70 vectors41 ranks41) a b

theorem halfFastOK41 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast41 B tags = fast41 B tags := by
  calc
    _ = treeFast41 B tags := core_halfOrbitGramRoots 25 B 4 _ _ halfCoeffSym41
    _ = _ := treeFastOK41 B tags

end Erdos23Certificate90H8Core
