import Erdos23Certificate90H8CoreSym44Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff44 := shortcutOrbit 32 autos44 coefficient44
def halfFast44 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 2 (taggedRepresentatives tags 0x1) halfCoeff44

end Erdos23Certificate90H8Core
