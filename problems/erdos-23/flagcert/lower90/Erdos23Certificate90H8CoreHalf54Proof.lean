import Erdos23Certificate90H8CoreHalf54Data
import Erdos23Certificate90H8CoreSym54Proof
import FlagReplayGramHalfSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym54 (a b : ℕ) : halfCoeff54 a b = halfCoeff54 b a := by
  unfold halfCoeff54
  exact core_shortcutOrbit_symm 128 _ _ (core_denseCoeff_symm 128 32 vectors54 ranks54) a b

theorem halfFastOK54 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast54 B tags = tg54 B tags := by
  calc
    _ = symFast54 B tags := core_halfOrbitGramRoots 25 B 3 _ _ halfCoeffSym54
    _ = _ := symFastOK54 B tags

end Erdos23Certificate90H8Core
