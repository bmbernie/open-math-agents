import Erdos23Certificate90H8CorePack48Data
import FlagReplayGramSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def symFast48 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 B 3 (taggedRepresentatives tags 0x3)
    (shortcutOrbit 128 autos48 packCoeff48)

end Erdos23Certificate90H8Core
