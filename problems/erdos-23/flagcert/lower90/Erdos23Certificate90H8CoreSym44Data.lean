import Erdos23Certificate90H8CoreLeaf44
import FlagReplayGramSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def symFast44 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 B 2 (taggedRepresentatives tags 0x1)
    (shortcutOrbit 32 autos44 coefficient44)

end Erdos23Certificate90H8Core
