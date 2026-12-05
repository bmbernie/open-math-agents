import Erdos23Certificate90H8CoreHalf48Data
import Erdos23Certificate90H8CoreSym48Proof
import FlagReplayGramHalfSymmetry
import Erdos23Certificate90H8CorePack48Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym48 (a b : ℕ) : halfCoeff48 a b = halfCoeff48 b a := by
  unfold halfCoeff48
  rw [packCoeffOK48]
  exact core_shortcutOrbit_symm 128 _ _ (core_denseCoeff_symm 128 12 vectors48 ranks48) a b

theorem halfFastOK48 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast48 B tags = fast48 B tags := by
  calc
    _ = symFast48 B tags := core_halfOrbitGramRoots 25 B 3 _ _ halfCoeffSym48
    _ = _ := symFastOK48 B tags

end Erdos23Certificate90H8Core
