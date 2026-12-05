import Erdos23Certificate90H8CoreSym53Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff53 := shortcutOrbit 128 autos53 coefficient53
def halfFast53 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 3 (taggedRepresentatives tags 0x0) halfCoeff53

end Erdos23Certificate90H8Core
