import Erdos23Certificate90H8CoreSym48Data
import FlagReplayGramHalf

namespace Erdos23Certificate90H8Core
set_option maxHeartbeats 0
set_option maxRecDepth 16000

open Erd23Core

def halfCoeff48 := shortcutOrbit 128 autos48 packCoeff48
def halfFast48 (B : Matrix 8) (tags : List (RootTag 8)) : Int :=
  halfOrbitGramRoots 25 B 3 (taggedRepresentatives tags 0x3) halfCoeff48

end Erdos23Certificate90H8Core
