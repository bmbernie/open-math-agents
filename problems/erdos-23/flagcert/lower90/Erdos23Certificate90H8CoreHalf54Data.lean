import Erdos23Certificate90H8CoreSym54Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff54 := shortcutOrbit 128 autos54 coefficient54
def halfFast54 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 3 (taggedRepresentatives tags 0x1) halfCoeff54

end Erdos23Certificate90H8Core
