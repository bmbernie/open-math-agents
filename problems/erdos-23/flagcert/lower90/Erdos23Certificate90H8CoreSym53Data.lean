import Erdos23Certificate90H8CoreLeaf53
import FlagReplayGramSymmetry

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def symFast53 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  orbitGramRoots 25 B 3 (taggedRepresentatives tags 0x0)
    (shortcutOrbit 128 autos53 coefficient53)

end Erdos23Certificate90H8Core
