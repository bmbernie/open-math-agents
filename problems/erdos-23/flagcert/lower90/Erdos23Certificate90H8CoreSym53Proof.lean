import Erdos23Certificate90H8CoreSym53Data
import FlagReplayGramSymmetryProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erd23Core Erdos23Enumeration

private theorem symmetryOK53 : checkGramSymmetry 128 50 vectors53 ranks53 autos53 = true := by
  decide +kernel

theorem symFastOK53 (B : Matrix 8) (tags : List (RootTag 8)) :
    symFast53 B tags = tg53 B tags := by
  unfold symFast53 tg53
  exact congrArg (orbitGramRoots 25 B 3 (taggedRepresentatives tags 0x0))
    (core_shortcutOrbit 128 50 vectors53 ranks53 autos53 symmetryOK53)

end Erdos23Certificate90H8Core
