import Erdos23Certificate90H8CoreHalf44Data
import Erdos23Certificate90H8CoreSym44Proof
import FlagReplayGramHalfSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 18000

open Erdos23Enumeration Erd23Core

theorem halfCoeffSym44 (a b : ℕ) : halfCoeff44 a b = halfCoeff44 b a := by
  unfold halfCoeff44
  exact core_shortcutOrbit_symm 32 _ _ (core_denseCoeff_symm 32 6 vectors44 ranks44) a b

theorem halfFastOK44 (B : Matrix 8) (tags : List (RootTag 8)) : halfFast44 B tags = tg44 B tags := by
  calc
    _ = symFast44 B tags := core_halfOrbitGramRoots 25 B 2 _ _ halfCoeffSym44
    _ = _ := symFastOK44 B tags

end Erdos23Certificate90H8Core
