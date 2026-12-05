import Erdos23Certificate90H8CoreSym44Data
import FlagReplayGramSymmetryProof

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erd23Core Erdos23Enumeration

private theorem symmetryOK44 : checkGramSymmetry 32 6 vectors44 ranks44 autos44 = true := by
  decide +kernel

theorem symFastOK44 (B : Matrix 8) (tags : List (RootTag 8)) :
    symFast44 B tags = tg44 B tags := by
  unfold symFast44 tg44
  exact congrArg (orbitGramRoots 25 B 2 (taggedRepresentatives tags 0x1))
    (core_shortcutOrbit 32 6 vectors44 ranks44 autos44 symmetryOK44)

end Erdos23Certificate90H8Core
