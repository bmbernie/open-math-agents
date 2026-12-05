import Erdos23Certificate90H8CoreHalf53Data
import Erdos23Certificate90H8CoreSym53Proof
import FlagReplayGramHalfSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym53 (a b : ℕ) : halfCoeff53 a b = halfCoeff53 b a := by
  unfold halfCoeff53
  exact core_shortcutOrbit_symm 128 _ _ (core_denseCoeff_symm 128 50 vectors53 ranks53) a b

theorem halfFastOK53 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast53 B tags = tg53 B tags := by
  calc
    _ = symFast53 B tags := core_halfOrbitGramRoots 25 B 3 _ _ halfCoeffSym53
    _ = _ := symFastOK53 B tags

end Erdos23Certificate90H8Core
