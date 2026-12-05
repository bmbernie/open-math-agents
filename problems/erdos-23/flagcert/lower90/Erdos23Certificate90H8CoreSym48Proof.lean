import Erdos23Certificate90H8CoreSym48Data
import FlagReplayGramSymmetryProof
import Erdos23Certificate90H8CorePack48Checked

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 22000

open Erd23Core Erdos23Enumeration

private theorem symmetryOK48 : checkGramSymmetry 128 12 vectors48 ranks48 autos48 = true := by
  decide +kernel

theorem symFastOK48 (B : Matrix 8) (tags : List (RootTag 8)) :
    symFast48 B tags = fast48 B tags := by
  unfold symFast48 fast48
  rw [packCoeffOK48]
  exact congrArg (orbitGramRoots 25 B 3 (taggedRepresentatives tags 0x3))
    (core_shortcutOrbit 128 12 vectors48 ranks48 autos48 symmetryOK48)

end Erdos23Certificate90H8Core
