import Erdos23Certificate90H8CoreSym54Data
import FlagReplayGramSymmetryProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erd23Core Erdos23Enumeration

private theorem symmetryOK54 : checkGramSymmetry 128 32 vectors54 ranks54 autos54 = true := by
  decide +kernel

theorem symFastOK54 (B : Matrix 8) (tags : List (RootTag 8)) :
    symFast54 B tags = tg54 B tags := by
  unfold symFast54 tg54
  exact congrArg (orbitGramRoots 25 B 3 (taggedRepresentatives tags 0x1))
    (core_shortcutOrbit 128 32 vectors54 ranks54 autos54 symmetryOK54)

end Erdos23Certificate90H8Core
